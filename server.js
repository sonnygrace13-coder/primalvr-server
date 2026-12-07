#!/usr/bin/env node
'use strict';
// PRIMAL VR relay server. Zero dependencies (Node 18+). Implements the WebSocket protocol itself.
//   node server/server.js            PORT=8080 MAX_PLAYERS=10 ORIGINS=https://yourgame.itch.io,https://html-classic.itch.zone TRUST_PROXY=1
// Rooms are created on demand by room code. The server is authoritative for: who is in a room, staff RANK (verified here, not trusted from clients),
// which staff cosmetics a player may show, rate limits and message validation.
const http = require('http'), crypto = require('crypto'), fs = require('fs'), path = require('path');
const PORT = +process.env.PORT || 8080, MAXP = Math.max(2, +process.env.MAX_PLAYERS || 10), TRUST = process.env.TRUST_PROXY === '1';
const ORIGINS = (process.env.ORIGINS || '').split(',').map(s => s.trim()).filter(Boolean);
const MAX_FRAME = 8192, MAX_PER_IP = +process.env.MAX_PER_IP || 12;
let CFG = null; try { CFG = JSON.parse(fs.readFileSync(path.join(__dirname, 'staffcfg.json'), 'utf8')); } catch (e) { console.log('[staff] no staffcfg.json: staff login disabled'); }
let SECRET = process.env.SECRET; if (!SECRET) { const f = path.join(__dirname, '.secret'); try { SECRET = fs.readFileSync(f, 'utf8').trim(); } catch (e) { SECRET = crypto.randomBytes(32).toString('hex'); try { fs.writeFileSync(f, SECRET, { mode: 0o600 }); } catch (e2) {} } }
const STAFF_ITEMS = { badge_mod: 1, badge_admin: 2, badge_owner: 3, modcap: 1, sgauntlet: 1, visor: 2, wings: 2, phoenix: 3, inferno: 3 };
const RANKS = ['PLAYER', 'MOD', 'ADMIN', 'OWNER'];
const rooms = new Map(), ipCount = new Map(), ipFails = new Map();
let nextId = 1;
const norm = c => String(c || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
const tsEq = (a, b) => { a = Buffer.from(String(a)); b = Buffer.from(String(b)); return a.length === b.length && crypto.timingSafeEqual(a, b); };
const entries = () => CFG ? [CFG.owner].concat(CFG.staff) : [];
const tokenFor = e => e.id + '.' + crypto.createHmac('sha256', SECRET).update('tok|' + e.id + '|' + CFG.epoch + '|' + e.rank).digest('hex');
function checkCode(code) {
  if (!CFG) return null; const h = crypto.pbkdf2Sync(Buffer.from(norm(code), 'utf8'), Buffer.from(CFG.salt, 'hex'), CFG.iter, 32, 'sha256').toString('hex'); let hit = null;
  for (const e of entries()) if (tsEq(e.h, h)) hit = e; return hit;
}
function checkToken(tok) { if (!CFG || typeof tok !== 'string') return null; const e = entries().find(x => tok.startsWith(x.id + '.')); return e && tsEq(tokenFor(e), tok) ? e : null; }

// ---------- minimal WebSocket ----------
function frame(op, payload) {
  const n = payload.length; let h;
  if (n < 126) h = Buffer.from([0x80 | op, n]); else if (n < 65536) { h = Buffer.alloc(4); h[0] = 0x80 | op; h[1] = 126; h.writeUInt16BE(n, 2); } else { h = Buffer.alloc(10); h[0] = 0x80 | op; h[1] = 127; h.writeBigUInt64BE(BigInt(n), 2); }
  return Buffer.concat([h, payload]);
}
class Conn {
  constructor(sock, ip) { this.sock = sock; this.ip = ip; this.buf = Buffer.alloc(0); this.frag = null; this.id = 0; this.room = null; this.name = 'GORILLA'; this.rank = 0; this.sid = ''; this.alive = true; this.closed = false; this.tok = 60; this.tt = Date.now(); this.lastPose = ''; this.authFails = 0; }
  send(o) { if (this.closed) return; try { this.sock.write(frame(1, Buffer.from(JSON.stringify(o)))); } catch (e) {} }
  close(code, why) { if (this.closed) return; this.closed = true; try { const p = Buffer.alloc(2 + Buffer.byteLength(why || '')); p.writeUInt16BE(code || 1000, 0); p.write(why || '', 2); this.sock.write(frame(8, p)); } catch (e) {} try { this.sock.end(); } catch (e) {} this.cleanup(); }
  cleanup() { if (this.done) return; this.done = true; leave(this); const c = (ipCount.get(this.ip) || 1) - 1; if (c <= 0) ipCount.delete(this.ip); else ipCount.set(this.ip, c); }
  feed(d) {
    this.buf = Buffer.concat([this.buf, d]); if (this.buf.length > MAX_FRAME * 4) return this.close(1009, 'too big');
    for (;;) {
      const b = this.buf; if (b.length < 2) return; const fin = !!(b[0] & 0x80), op = b[0] & 15, masked = !!(b[1] & 0x80); let len = b[1] & 127, off = 2;
      if (!masked) return this.close(1002, 'unmasked');
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; } else if (len === 127) { if (b.length < 10) return; const big = b.readBigUInt64BE(2); if (big > BigInt(MAX_FRAME)) return this.close(1009, 'too big'); len = Number(big); off = 10; }
      if (len > MAX_FRAME) return this.close(1009, 'too big'); if (b.length < off + 4 + len) return;
      const mask = b.slice(off, off + 4), pl = Buffer.from(b.slice(off + 4, off + 4 + len)); for (let i = 0; i < len; i++) pl[i] ^= mask[i & 3];
      this.buf = b.slice(off + 4 + len);
      if (op === 8) return this.close(1000, ''); if (op === 9) { try { this.sock.write(frame(10, pl)); } catch (e) {} continue; } if (op === 10) { this.alive = true; continue; }
      if (op === 1 || op === 0) { if (op === 1) this.frag = []; if (!this.frag) return this.close(1002, 'bad frag'); this.frag.push(pl); if (this.frag.reduce((s, x) => s + x.length, 0) > MAX_FRAME) return this.close(1009, 'too big'); if (fin) { const s = Buffer.concat(this.frag).toString('utf8'); this.frag = null; this.onText(s); if (this.closed) return; } }
      else if (op === 2) return this.close(1003, 'text only');
    }
  }
  onText(s) {
    const now = Date.now(); this.tok = Math.min(120, this.tok + (now - this.tt) / 1000 * 60); this.tt = now; if (--this.tok < 0) { this.strikes = (this.strikes || 0) + 1; if (this.strikes > 200) this.close(1008, 'rate limit'); return; }
    let m; try { m = JSON.parse(s); } catch (e) { return; } if (!m || typeof m !== 'object' || typeof m.t !== 'string') return; handle(this, m);
  }
}
const cleanName = n => String(n || '').toUpperCase().replace(/[^A-Z0-9 ]/g, '').trim().slice(0, 12) || 'GORILLA';
const cleanRoom = r => String(r || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 10);
const num = (v, lim) => typeof v === 'number' && isFinite(v) && Math.abs(v) <= lim;
const vec = (a, n, lim) => Array.isArray(a) && a.length === n && a.every(v => num(v, lim));
function cleanPose(p, c) {
  if (!p || typeof p !== 'object') return null;
  if (!vec(p.hp, 3, 600) || !vec(p.lp, 3, 600) || !vec(p.rp, 3, 600) || !vec(p.hq, 4, 1.01) || !vec(p.lq, 4, 1.01) || !vec(p.rq, 4, 1.01) || !vec(p.fl, 4, 1.01) || !vec(p.fr, 4, 1.01)) return null;
  const eq = {}; if (p.eq && typeof p.eq === 'object') { let n = 0; for (const k of Object.keys(p.eq)) { if (++n > 12) break; const v = p.eq[k]; if (typeof v !== 'string' || v.length > 24 || k.length > 12) continue; if (STAFF_ITEMS[v] && c.rank < STAFF_ITEMS[v]) continue; eq[k] = v; } }   // staff cosmetics: only if the SERVER verified the rank
  return { hp: p.hp, hq: p.hq, lp: p.lp, lq: p.lq, rp: p.rp, rq: p.rq, fl: p.fl, fr: p.fr, fur: num(p.fur, 0xffffff) ? p.fur | 0 : 0x5a4a3a, eq, beast: p.beast ? 1 : 0, wp: typeof p.wp === 'string' && p.wp.length < 12 ? p.wp : null };
}
function bcast(room, o, except) { const s = Buffer.from(JSON.stringify(o)); const f = frame(1, s); for (const c of room.values()) if (c !== except && !c.closed) { try { c.sock.write(f); } catch (e) {} } }
function leave(c) { if (!c.room) return; const r = rooms.get(c.room); if (r) { r.delete(c.id); bcast(r, { t: 'leave', id: c.id }); if (!r.size) rooms.delete(c.room); } c.room = null; }
function handle(c, m) {
  if (m.t === 'ping') return c.send({ t: 'pong' });
  if (m.t === 'join') {
    if (c.room) return; const code = cleanRoom(m.room); if (!code) return c.send({ t: 'err', msg: 'bad room code' });
    let r = rooms.get(code); if (!r) { r = new Map(); rooms.set(code, r); } if (r.size >= MAXP) return c.send({ t: 'err', msg: 'room full', full: 1 });
    c.id = nextId++; c.name = cleanName(m.name); c.room = code; r.set(c.id, c);
    const tk = m.tok ? checkToken(m.tok) : null; if (tk) { c.rank = tk.rank; c.sid = tk.id; }
    c.send({ t: 'welcome', id: c.id, room: code, max: MAXP, pvp: !!(CFG && CFG.pvp), rank: c.rank, players: [...r.values()].filter(x => x !== c).map(x => ({ id: x.id, name: x.name, rank: x.rank })) });
    bcast(r, { t: 'join', id: c.id, name: c.name, rank: c.rank }, c); return;
  }
  if (!c.room) return; const room = rooms.get(c.room); if (!room) return;
  if (m.t === 'pose') { const p = cleanPose(m.p, c); if (!p) return; bcast(room, { t: 'pose', id: c.id, r: c.rank, lvl: typeof m.lvl === 'string' ? m.lvl.slice(0, 16) : '', p }, c); return; }
  if (m.t === 'name') { c.name = cleanName(m.name); bcast(room, { t: 'name', id: c.id, name: c.name }); return; }
  if (m.t === 'fire') {   // visual-only weapon effect relay; the server only forwards it for players it verified as staff of the right rank
    const need = { flame: 1, plasma: 1, firework: 2, cannon: 3 }[m.k]; if (!need || c.rank < need || !vec(m.p, 3, 600) || !vec(m.d, 3, 1.01)) return; bcast(room, { t: 'fire', id: c.id, k: m.k, p: m.p, d: m.d, lvl: typeof m.lvl === 'string' ? m.lvl.slice(0, 16) : '' }, c); return;
  }
  if (m.t === 'auth') {
    if (!CFG) return c.send({ t: 'autherr', msg: 'staff login not enabled on this server' });
    const f = ipFails.get(c.ip) || { n: 0, until: 0 }, now = Date.now(); if (f.until > now) return c.send({ t: 'autherr', msg: 'LOCKED ' + Math.ceil((f.until - now) / 1000) + 's' });
    let e = m.tok ? checkToken(m.tok) : null; if (!e && m.code) e = checkCode(m.code);
    if (!e) { f.n++; if (f.n >= 5) f.until = now + Math.min(900, 30 * Math.pow(2, f.n - 5)) * 1000; ipFails.set(c.ip, f); return c.send({ t: 'autherr', msg: f.until > now ? 'TOO MANY TRIES - LOCKED' : 'INVALID CODE' }); }
    ipFails.delete(c.ip); c.rank = e.rank; c.sid = e.id; c.send({ t: 'authok', rank: e.rank, name: e.name, tok: tokenFor(e) }); bcast(room, { t: 'rank', id: c.id, rank: c.rank }); return;
  }
  if (m.t === 'unauth') { c.rank = 0; c.sid = ''; bcast(room, { t: 'rank', id: c.id, rank: 0 }); }
}
const server = http.createServer((q, s) => {
  if (q.url === '/health') { let n = 0; for (const r of rooms.values()) n += r.size; s.writeHead(200, { 'content-type': 'application/json', 'access-control-allow-origin': '*' }); return s.end(JSON.stringify({ ok: true, rooms: rooms.size, players: n, max: MAXP })); }
  s.writeHead(404); s.end();
});
server.on('upgrade', (q, sock) => {
  const ip = (TRUST && q.headers['x-forwarded-for'] ? String(q.headers['x-forwarded-for']).split(',')[0].trim() : q.socket.remoteAddress) || '?';
  const key = q.headers['sec-websocket-key'], origin = q.headers.origin;
  if (!key || String(q.headers.upgrade).toLowerCase() !== 'websocket' || q.headers['sec-websocket-version'] !== '13') { sock.end('HTTP/1.1 400 Bad Request\r\n\r\n'); return; }
  if (ORIGINS.length && (!origin || ORIGINS.indexOf(origin) < 0)) { sock.end('HTTP/1.1 403 Forbidden\r\n\r\n'); return; }
  if ((ipCount.get(ip) || 0) >= MAX_PER_IP) { sock.end('HTTP/1.1 429 Too Many Requests\r\n\r\n'); return; }
  ipCount.set(ip, (ipCount.get(ip) || 0) + 1);
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64') + '\r\n\r\n');
  sock.setNoDelay(true); const c = new Conn(sock, ip); const joinTimer = setTimeout(() => { if (!c.room) c.close(1008, 'join timeout'); }, 10000);
  sock.on('data', d => { try { c.feed(d); } catch (e) { c.close(1011, 'error'); } }); sock.on('close', () => { clearTimeout(joinTimer); c.closed = true; c.cleanup(); }); sock.on('error', () => { c.closed = true; c.cleanup(); });
  c.timer = setInterval(() => { if (c.closed) return clearInterval(c.timer); if (!c.alive) return c.close(1001, 'timeout'); c.alive = false; try { sock.write(frame(9, Buffer.alloc(0))); } catch (e) {} }, 20000); sock.on('close', () => clearInterval(c.timer));
});
if (require.main === module) server.listen(PORT, () => console.log('PRIMAL VR server on :' + PORT + '  max ' + MAXP + '/room  origins: ' + (ORIGINS.join(',') || 'any') + '  staff login: ' + (CFG ? 'on' : 'off')));
module.exports = { server, rooms, STAFF_ITEMS };
