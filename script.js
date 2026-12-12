'use strict';
/* ============ helpers ============ */
const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)];
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 10);
const fmt = s => isFinite(s) ? `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}` : '0:00';
let toastT;
const toast = m => { const t = $('#toast'); t.textContent = m; t.classList.add('show'); clearTimeout(toastT); toastT = setTimeout(() => t.classList.remove('show'), 2200); };
const download = (name, text, type) => { const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([text], { type })); a.download = name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 1000); };
const rnd = n => { const a = new Uint32Array(1); crypto.getRandomValues(a); return Math.floor(a[0] / 2 ** 32 * n); };
// Fisher–Yates with a crypto RNG: unbiased, no repeats until the list is exhausted
const fy = a => { for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };

/* ============ IndexedDB (tracks meta / audio blobs / key-value) ============ */
const dbp = new Promise((res, rej) => {
  const r = indexedDB.open('localplayer', 1);
  r.onupgradeneeded = () => { const d = r.result; d.createObjectStore('tracks', { keyPath: 'id' }); d.createObjectStore('blobs'); d.createObjectStore('kv'); };
  r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error);
});
const tx = async (store, mode, fn) => {
  const d = await dbp;
  return new Promise((res, rej) => { const t = d.transaction(store, mode); const req = fn(t.objectStore(store)); t.oncomplete = () => res(req && req.result); t.onerror = () => rej(t.error); });
};
const idb = {
  all: s => tx(s, 'readonly', o => o.getAll()),
  get: (s, k) => tx(s, 'readonly', o => o.get(k)),
  put: (s, v, k) => tx(s, 'readwrite', o => o.put(v, k)),
  del: (s, k) => tx(s, 'readwrite', o => o.delete(k)),
};

/* ============ state ============ */
const S = {
  tracks: new Map(),          // id -> track record
  playlists: [],              // {id,name,ids[]}
  favs: new Set(),
  ghosts: {},                 // key -> track record restored from a backup whose audio isn't re-added yet
  view: 'library', sel: new Set(), shown: [],
  queue: [], orig: null, qi: -1,
  opt: { cf: 0, vol: 0.8, shuffle: false, repeat: 'off' },
  filt: { q: '', artist: '', album: '', genre: '', year: '', br: '', tag: '' },
};
const kv = (k, v) => idb.put('kv', v, k);
const persist = {
  pl: () => kv('playlists', S.playlists), favs: () => kv('favs', [...S.favs]), opt: () => kv('opt', S.opt),
  queue: () => kv('queue', { ids: S.queue, qi: S.qi }), ghosts: () => kv('ghosts', S.ghosts),
};

/* ============ tag reading: ID3v2.3/2.4 (+ID3v1), MPEG bitrate, embedded art ============ */
const dec = (b, enc) => { try { return new TextDecoder(['iso-8859-1', 'utf-16', 'utf-16be', 'utf-8'][enc] || 'utf-8').decode(b).replace(/\0+$/, '').replace(/\0/g, '; ').trim(); } catch { return ''; } };
const BR1 = [0,32,40,48,56,64,80,96,112,128,160,192,224,256,320], BR2 = [0,8,16,24,32,40,48,56,64,80,96,112,128,144,160], SR = [44100,48000,32000];

function mpegInfo(u, start, size) {
  for (let i = start; i < u.length - 12; i++) {
    if (u[i] !== 0xFF || (u[i + 1] & 0xE0) !== 0xE0) continue;
    const ver = (u[i + 1] >> 3) & 3, layer = (u[i + 1] >> 1) & 3, bi = u[i + 2] >> 4, si = (u[i + 2] >> 2) & 3;
    if (ver === 1 || layer !== 1 || !bi || bi === 15 || si === 3) continue;
    const v1 = ver === 3, rate = SR[si] / (v1 ? 1 : ver === 2 ? 2 : 4), spf = v1 ? 1152 : 576, mono = (u[i + 3] >> 6) === 3;
    let kbps = (v1 ? BR1 : BR2)[bi], dur = (size - i) * 8 / (kbps * 1000);
    const x = i + 4 + (u[i + 1] & 1 ? 0 : 2) + (v1 ? (mono ? 17 : 32) : (mono ? 9 : 17));
    const tag = String.fromCharCode(u[x], u[x + 1], u[x + 2], u[x + 3]);
    if ((tag === 'Xing' || tag === 'Info') && (u[x + 7] & 1)) {
      dur = new DataView(u.buffer, u.byteOffset).getUint32(x + 8) * spf / rate;
      if (tag === 'Xing') kbps = (size - i) * 8 / dur / 1000; // VBR average
    }
    return { bitrate: Math.round(kbps), duration: dur };
  }
  return {};
}

function readID3(buf, tagEnd, size) {
  const u = new Uint8Array(buf), v = new DataView(buf), m = {};
  if (tagEnd && u[3] >= 3) {
    const ver = u[3], sy = p => (u[p] << 21) | (u[p + 1] << 14) | (u[p + 2] << 7) | u[p + 3];
    let p = 10; const end = Math.min(tagEnd, u.length);
    if (u[5] & 0x40) p += ver === 4 ? sy(10) : v.getUint32(10) + 4;
    while (p + 10 <= end) {
      const id = String.fromCharCode(u[p], u[p + 1], u[p + 2], u[p + 3]);
      if (!/^[A-Z0-9]{4}$/.test(id)) break;
      const sz = ver === 4 ? sy(p + 4) : v.getUint32(p + 4);
      const body = u.subarray(p + 10, p + 10 + sz); p += 10 + sz;
      if (!sz) continue;
      if (id === 'APIC') {
        const enc = body[0]; let i = 1; while (i < body.length && body[i]) i++;
        const mime = dec(body.subarray(1, i), 0); i += 2;               // skip null + picture type
        if (enc === 1 || enc === 2) { while (i < body.length - 1 && !(body[i] === 0 && body[i + 1] === 0)) i += 2; i += 2; }
        else { while (i < body.length && body[i]) i++; i++; }
        if (i < body.length && !m.art) m.art = new Blob([body.slice(i)], { type: /^image\//.test(mime) ? mime : 'image/jpeg' });
      } else if (id[0] === 'T' && id !== 'TXXX') {
        const t = dec(body.subarray(1), body[0]);
        if (id === 'TIT2') m.title = t; else if (id === 'TPE1') m.artist = t; else if (id === 'TPE2') m.aartist = t;
        else if (id === 'TALB') m.album = t; else if (id === 'TCON') m.genre = t.replace(/^(\(\d+\))+/, '').replace(/^\d+$/, '').trim();
        else if (id === 'TYER' || id === 'TDRC') m.year = m.year || (t.match(/\d{4}/) || [''])[0];
        else if (id === 'TRCK') m.track = parseInt(t) || 0;
      }
    }
  }
  if (!m.artist && m.aartist) m.artist = m.aartist;
  return Object.assign(m, mpegInfo(u, tagEnd, size));
}

// Fallback rules: "Artist/Album/01 - Title.mp3", "Artist - Title.mp3", "01 Title.mp3"
function fromPath(file) {
  const parts = (file.webkitRelativePath || file.name).split('/'); let base = parts.pop().replace(/\.[^.]+$/, ''), m; const o = {};
  if ((m = base.match(/^(\d{1,3})\s*[-._)]\s*(.+)$/))) { o.track = +m[1]; base = m[2]; }
  if ((m = base.match(/^(.+?)\s+-\s+(.+)$/))) { o.artist = m[1].trim(); o.title = m[2].trim(); } else o.title = base.trim();
  if (parts.length) { o.album = parts[parts.length - 1]; if (parts.length > 1) o.folderArtist = parts[parts.length - 2]; }
  return o;
}

async function parseFile(file) {
  const fp = fromPath(file); let t = {};
  try {
    const head = new Uint8Array(await file.slice(0, 10).arrayBuffer());
    const tagEnd = (head[0] === 0x49 && head[1] === 0x44 && head[2] === 0x33) ? 10 + ((head[6] << 21) | (head[7] << 14) | (head[8] << 7) | head[9]) : 0;
    t = readID3(await file.slice(0, tagEnd + 65536).arrayBuffer(), tagEnd, file.size);
    const v1 = new Uint8Array(await file.slice(-128).arrayBuffer());
    if (String.fromCharCode(v1[0], v1[1], v1[2]) === 'TAG') {
      const f = (a, b) => dec(v1.subarray(a, b), 0);
      t.title = t.title || f(3, 33); t.artist = t.artist || f(33, 63); t.album = t.album || f(63, 93); t.year = t.year || f(93, 97);
    }
  } catch (e) { console.warn('Tag parse failed:', file.name, e); }
  return {
    title: t.title || fp.title || file.name, artist: t.artist || fp.artist || fp.folderArtist || '',
    album: t.album || fp.album || '', genre: t.genre || '', year: t.year || '', track: t.track || fp.track || 0,
    bitrate: t.bitrate || 0, duration: t.duration || 0, art: t.art || null, tags: [],
  };
}

async function addFiles(files) {
  files = [...files].filter(f => /^audio\//.test(f.type) || /\.(mp3|m4a|ogg|flac|wav)$/i.test(f.name));
  const keys = new Set([...S.tracks.values()].map(t => t.key)); let n = 0, added = 0;
  for (const f of files) {
    if (++n % 5 === 1) toast(`Importing ${n}/${files.length}…`);
    const key = f.name + '|' + f.size; if (keys.has(key)) continue;
    const parsed = await parseFile(f), g = S.ghosts[key];
    const t = { ...parsed, ...(g || {}), art: parsed.art, id: g?.id || uid(), key, file: f.name, added: Date.now() };
    if (g) delete S.ghosts[key];
    await idb.put('blobs', f, t.id); await idb.put('tracks', t);
    S.tracks.set(t.id, t); keys.add(key); added++;
  }
  persist.ghosts(); dataChanged(); toast(`Added ${added} track${added === 1 ? '' : 's'}`);
}

/* ============ audio engine (Web Audio: sample-accurate gapless + crossfade) ============ */
const AC = new (window.AudioContext || window.webkitAudioContext)();
const master = AC.createGain(); master.connect(AC.destination);
const E = { cur: null, nxt: null, old: null, token: 0, stok: 0, noNext: false };
const bufCache = new Map();
async function getBuf(id) {
  if (bufCache.has(id)) return bufCache.get(id);
  const blob = await idb.get('blobs', id);
  const b = await AC.decodeAudioData(await blob.arrayBuffer());
  bufCache.set(id, b); if (bufCache.size > 3) bufCache.delete(bufCache.keys().next().value);
  return b;
}
function voice(buf, when, offset, fadeIn) {            // src -> fade-in gain -> fade-out gain -> master
  const src = AC.createBufferSource(); src.buffer = buf;
  const g = AC.createGain(), fo = AC.createGain();
  src.connect(g); g.connect(fo); fo.connect(master);
  if (fadeIn > 0) { g.gain.setValueAtTime(0, when); g.gain.linearRampToValueAtTime(1, when + fadeIn); }
  src.onended = () => { try { fo.disconnect(); } catch {} };
  src.start(when, offset);
  return { src, g, fo, buf, t0: when - offset };
}
const killVoice = v => { if (!v) return; try { v.fo.gain.cancelScheduledValues(0); v.fo.gain.setTargetAtTime(0, AC.currentTime, 0.01); v.src.stop(AC.currentTime + 0.06); } catch {} };
function killNext() {
  E.stok++;
  if (E.nxt) { try { E.nxt.src.onended = null; E.nxt.src.stop(); E.nxt.fo.disconnect(); } catch {} E.nxt = null; if (E.cur) { E.cur.fo.gain.cancelScheduledValues(0); E.cur.fo.gain.value = 1; } }
}
function nextIdx() {                                     // index of the track that follows the current one
  const n = S.queue.length; if (!n) return null;
  if (S.opt.repeat === 'one') return S.qi;
  if (S.qi + 1 < n) return S.qi + 1;
  if (S.opt.repeat !== 'all') return null;
  if (n === 1) return 0;
  if (S.opt.shuffle) {                                   // new shuffle cycle; current track becomes its head so it can't repeat back-to-back
    const rest = S.queue.filter((_, i) => i !== S.qi);
    S.queue = [S.queue[S.qi], ...fy(rest)]; S.qi = 0; return 1;
  }
  return 0;
}
async function scheduleNext() {
  killNext(); const st = E.stok;
  const ni = nextIdx(); E.noNext = ni == null; if (ni == null || !E.cur) return;
  const buf = await getBuf(S.queue[ni]).catch(() => null);
  if (!buf || st !== E.stok || !E.cur) return;
  const cf = Math.max(0, Math.min(S.opt.cf, E.cur.buf.duration / 2, buf.duration / 2));
  const when = Math.max(E.cur.t0 + E.cur.buf.duration - cf, AC.currentTime + 0.01);
  const v = voice(buf, when, 0, cf); v.idx = ni; v.start = when;
  if (cf > 0) { E.cur.fo.gain.setValueAtTime(1, when); E.cur.fo.gain.linearRampToValueAtTime(0, when + cf); }
  E.nxt = v;
}
async function startTrack(idx, offset = 0) {
  if (!S.queue[idx]) return;
  await AC.resume();
  const token = ++E.token; S.qi = idx; killNext(); killVoice(E.cur); killVoice(E.old); E.old = null;
  try {
    const buf = await getBuf(S.queue[idx]); if (token !== E.token) return;
    E.cur = voice(buf, AC.currentTime + 0.02, offset, 0);
    trackChanged(); scheduleNext();
  } catch (e) { console.error(e); toast('Could not decode: ' + (S.tracks.get(S.queue[idx])?.file || '')); if (idx + 1 < S.queue.length) startTrack(idx + 1); }
}
function stopPlayback() { killNext(); killVoice(E.cur); killVoice(E.old); E.cur = E.old = null; S.qi = Math.min(S.qi, 0); AC.suspend(); trackChanged(); }
const reschedule = () => { if (E.cur) scheduleNext(); };
const seekTo = t => startTrack(S.qi, Math.max(0, Math.min(t, (E.cur?.buf.duration || 1) - 0.1)));
function next() { const n = S.queue.length; if (!n) return; let i = S.qi + 1; if (i >= n) { if (S.opt.repeat === 'off') return stopPlayback(); i = 0; } startTrack(i); }
function prev() {
  if (!S.queue.length) return;
  if (E.cur && AC.currentTime - E.cur.t0 > 3) return seekTo(0);
  startTrack(S.qi > 0 ? S.qi - 1 : (S.opt.repeat === 'all' ? S.queue.length - 1 : 0));
}
function togglePlay() {
  if (!E.cur) return S.queue.length ? startTrack(Math.max(S.qi, 0)) : toast('Queue is empty');
  AC.state === 'running' ? AC.suspend() : AC.resume();
}
let seeking = false;
setInterval(() => {                                      // promote the pre-scheduled track once it starts sounding
  if (E.nxt && AC.currentTime >= E.nxt.start) { E.old = E.cur; E.cur = E.nxt; E.nxt = null; S.qi = E.cur.idx; trackChanged(); scheduleNext(); }
  if (E.cur && E.noNext && AC.currentTime > E.cur.t0 + E.cur.buf.duration + 0.05) return stopPlayback();
  if (E.cur && !seeking) {
    const d = E.cur.buf.duration, p = Math.max(0, Math.min(AC.currentTime - E.cur.t0, d));
    $('#seek').value = p / d * 1000; $('#tCur').textContent = fmt(p);
  }
}, 100);

/* ============ queue operations ============ */
function playList(ids, pos = 0) {
  ids = [...ids]; if (!ids.length) return; S.orig = null;
  if (S.opt.shuffle) { S.orig = [...ids]; const [first] = ids.splice(pos, 1); S.queue = [first, ...fy(ids)]; S.qi = 0; }
  else { S.queue = ids; S.qi = pos; }
  startTrack(S.qi);
}
function playNext(ids) { S.queue.splice(S.qi + 1, 0, ...ids); afterQueueEdit(); toast('Playing next'); }
function addQueue(ids) { S.queue.push(...ids); afterQueueEdit(); toast(`Added ${ids.length} to queue`); }
function afterQueueEdit() { persist.queue(); reschedule(); renderNav(); if (S.view === 'queue') render(); }
function toggleShuffle() {
  S.opt.shuffle = !S.opt.shuffle;
  if (S.opt.shuffle) { S.orig = [...S.queue]; S.queue = [...S.queue.slice(0, S.qi + 1), ...fy(S.queue.slice(S.qi + 1))]; }
  else if (S.orig) {
    const cur = S.queue[S.qi], left = new Map(); S.queue.forEach(id => left.set(id, (left.get(id) || 0) + 1));
    const out = []; S.orig.forEach(id => { if (left.get(id) > 0) { out.push(id); left.set(id, left.get(id) - 1); } });
    left.forEach((n, id) => { for (; n > 0; n--) out.push(id); });
    S.queue = out; S.qi = out.indexOf(cur); S.orig = null;
  }
  persist.opt(); afterQueueEdit(); syncCtl();
}
function moveItem(a, b) {
  if (a === b) return;
  if (S.view === 'queue') {
    const [x] = S.queue.splice(a, 1); S.queue.splice(b, 0, x);
    if (a === S.qi) S.qi = b; else if (a < S.qi && b >= S.qi) S.qi--; else if (a > S.qi && b <= S.qi) S.qi++;
    afterQueueEdit();
  } else {
    const p = curPl(); if (!p) return; const [x] = p.ids.splice(a, 1); p.ids.splice(b, 0, x); persist.pl(); render();
  }
}

/* ============ filtering / views ============ */
const curPl = () => S.view.startsWith('pl:') ? S.playlists.find(p => p.id === S.view.slice(3)) : null;
const cmp = (a, b) => (a.artist || '~').localeCompare(b.artist || '~') || a.album.localeCompare(b.album) || (a.track - b.track) || a.title.localeCompare(b.title);
function match(t) {
  const f = S.filt;
  if (f.artist && t.artist !== f.artist) return false; if (f.album && t.album !== f.album) return false;
  if (f.genre && t.genre !== f.genre) return false; if (f.year && t.year !== f.year) return false;
  if (f.br && !(t.bitrate >= +f.br)) return false; if (f.tag && !t.tags.includes(f.tag)) return false;
  if (f.q) { const h = [t.title, t.artist, t.album, t.genre, t.year, t.file, ...t.tags].join(' ').toLowerCase(); return f.q.toLowerCase().split(/\s+/).every(w => h.includes(w)); }
  return true;
}
function viewItems() {                                   // [{id, i}] i = index in the source array (queue / playlist)
  const v = S.view;
  if (v === 'queue') return S.queue.map((id, i) => ({ id, i }));
  if (v === 'library' || v === 'favorites') {
    const L = [...S.tracks.values()].filter(t => v === 'library' || S.favs.has(t.id)).sort(cmp);
    return L.map((t, i) => ({ id: t.id, i })).filter(x => match(S.tracks.get(x.id)));
  }
  const p = curPl(); return p ? p.ids.map((id, i) => ({ id, i })).filter(x => S.tracks.has(x.id) && match(S.tracks.get(x.id))) : [];
}
const filterActive = () => Object.values(S.filt).some(Boolean);

function renderNav() {
  const it = (v, label, n) => `<button class="nav ${S.view === v ? 'on' : ''}" data-v="${esc(v)}"><span>${esc(label)}</span><small>${n}</small></button>`;
  $('#nav').innerHTML = it('library', 'Library', S.tracks.size) + it('favorites', 'Favorites', [...S.favs].filter(i => S.tracks.has(i)).length) +
    it('queue', 'Queue', S.queue.length) + '<div class="sub">Playlists</div>' +
    S.playlists.map(p => it('pl:' + p.id, p.name, p.ids.filter(i => S.tracks.has(i)).length)).join('');
}
function renderFacets() {
  const L = [...S.tracks.values()], uniq = f => [...new Set(L.map(t => t[f]).filter(Boolean))].sort((a, b) => String(a).localeCompare(String(b), undefined, { numeric: true }));
  const fill = (k, vals, label) => { $('#f-' + k).innerHTML = `<option value="">${label}</option>` + vals.map(v => `<option${v == S.filt[k] ? ' selected' : ''}>${esc(v)}</option>`).join(''); };
  fill('artist', uniq('artist'), 'Artist'); fill('album', uniq('album'), 'Album'); fill('genre', uniq('genre'), 'Genre'); fill('year', uniq('year'), 'Year');
  fill('tag', [...new Set(L.flatMap(t => t.tags))].sort(), 'Tag');
}
function render() {
  renderNav();
  const items = viewItems(), isQ = S.view === 'queue', p = curPl();
  S.shown = items.map(x => x.id);
  $('#viewTitle').textContent = isQ ? 'Queue' : S.view === 'favorites' ? 'Favorites' : p ? p.name : 'Library';
  $('#count').textContent = `${items.length} track${items.length === 1 ? '' : 's'}`;
  $('#plTools').hidden = !p;
  const canDrag = isQ || (p && !filterActive());
  $('#list').innerHTML = items.length ? `<div class="row hd"><span></span><span>Title</span><span>Artist</span><span>Album</span><span>Genre</span><span>Year</span><span>Bitrate</span><span>Tags</span><span></span></div>` +
    items.map((x, pos) => {
      const t = S.tracks.get(x.id);
      return `<div class="row" draggable="${!!canDrag}" data-id="${x.id}" data-i="${x.i}" data-p="${pos}">
        <span><input type="checkbox" class="sel" ${S.sel.has(x.id) ? 'checked' : ''}></span>
        <span title="${esc(t.file)}">${esc(t.title)}</span><span>${esc(t.artist) || '—'}</span><span>${esc(t.album) || '—'}</span>
        <span>${esc(t.genre)}</span><span>${esc(t.year)}</span><span>${t.bitrate ? t.bitrate + ' kbps' : ''}</span>
        <span>${t.tags.map(g => `<span class="tag">${esc(g)}</span>`).join('')}</span>
        <span class="acts"><button data-a="play" title="Play">▶</button><button data-a="fav" class="${S.favs.has(x.id) ? 'on' : ''}" title="Favorite">${S.favs.has(x.id) ? '★' : '☆'}</button>
        <button data-a="next" title="Play next">⏭</button><button data-a="add" title="Add to queue">＋</button>${canDrag ? '<button data-a="rm" title="Remove">✕</button>' : ''}</span></div>`;
    }).join('') : `<div class="empty">${S.tracks.size ? 'Nothing here (check filters).' : 'Add MP3 files or a folder to get started.'}</div>`;
  markCurrent(); updateBulk();
}
const markCurrent = () => $$('.row[data-id]').forEach(r => r.classList.toggle('cur', S.view === 'queue' ? +r.dataset.i === S.qi && !!S.queue[S.qi] : r.dataset.id === S.queue[S.qi]));
const dataChanged = () => { renderFacets(); render(); };
function updateBulk() {
  $('#bulk').hidden = !S.sel.size; $('#selN').textContent = `${S.sel.size} selected`;
  $('#bulkPl').innerHTML = '<option value="">Add to playlist…</option>' + S.playlists.map(p => `<option value="${p.id}">${esc(p.name)}</option>`).join('') + '<option value="__new">New playlist…</option>';
}

/* ============ player UI ============ */
const artCache = new Map();
const artURL = id => { if (!artCache.has(id)) { const t = S.tracks.get(id); artCache.set(id, t?.art ? URL.createObjectURL(t.art) : null); } return artCache.get(id); };
function trackChanged() {
  const t = S.tracks.get(S.queue[S.qi]), img = $('#pArt'), a = t && artURL(t.id);
  $('#pTitle').textContent = t ? t.title : 'Nothing playing';
  $('#pSub').textContent = t ? [t.artist, t.album].filter(Boolean).join(' — ') : '';
  a ? img.src = a : img.removeAttribute('src');
  $('#tDur').textContent = fmt(E.cur ? E.cur.buf.duration : t?.duration); $('#seek').value = 0; $('#tCur').textContent = '0:00';
  document.title = t ? `${t.title} · Local Player` : 'Local Music Player';
  persist.queue(); markCurrent(); syncCtl(); renderNav();
}
function syncCtl() {
  $('#bPlay').textContent = E.cur && AC.state === 'running' ? '⏸' : '▶';
  $('#bShuf').classList.toggle('on', S.opt.shuffle);
  $('#bRep').classList.toggle('on', S.opt.repeat !== 'off');
  $('#bRep').textContent = S.opt.repeat === 'one' ? '🔂' : '🔁';
}
AC.onstatechange = syncCtl;

/* ============ metadata editing ============ */
function openEdit() {
  const ids = [...S.sel]; if (!ids.length) return;
  const one = ids.length === 1, t = S.tracks.get(ids[0]), f = $('#editForm').elements;
  $('#editTitle').textContent = one ? 'Edit track' : `Batch edit ${ids.length} tracks`;
  f.ttl.value = one ? t.title : ''; f.ttl.disabled = !one;
  ['artist', 'album', 'genre', 'year'].forEach(k => f[k].value = one ? t[k] || '' : '');
  f.tags.value = one ? t.tags.join(', ') : ''; f.onlyEmpty.checked = true; $('#onlyRow').hidden = one;
  $('#editHint').textContent = one ? 'Tags replace the existing tags.' : 'Blank fields stay unchanged. Tags are added to existing ones.';
  $('#editDlg').showModal();
}
$('#cancelEdit').onclick = () => $('#editDlg').close();
$('#editForm').onsubmit = async e => {
  e.preventDefault();
  const f = $('#editForm').elements, ids = [...S.sel], one = ids.length === 1, only = f.onlyEmpty.checked;
  const nt = f.tags.value.split(',').map(s => s.trim()).filter(Boolean);
  for (const id of ids) {
    const t = S.tracks.get(id); if (!t) continue;
    for (const k of ['artist', 'album', 'genre', 'year']) { const v = f[k].value.trim(); if (one) t[k] = v; else if (v && !(only && t[k])) t[k] = v; }
    if (one) { t.title = f.ttl.value.trim() || t.title; t.tags = nt; } else t.tags = [...new Set([...t.tags, ...nt])];
    await idb.put('tracks', t);
  }
  $('#editDlg').close(); dataChanged(); trackChanged(); toast('Saved');
};

/* ============ playlists / favorites / delete ============ */
function newPlaylist(name, ids = []) { name = (name || '').trim(); if (!name) return null; const p = { id: uid(), name, ids: [...ids] }; S.playlists.push(p); persist.pl(); return p; }
function addToPlaylist(pid, ids) { const p = S.playlists.find(x => x.id === pid); if (!p) return; const have = new Set(p.ids); ids.forEach(i => have.has(i) || p.ids.push(i)); persist.pl(); renderNav(); toast(`Added to “${p.name}”`); }
function toggleFav(ids) { const all = ids.every(i => S.favs.has(i)); ids.forEach(i => all ? S.favs.delete(i) : S.favs.add(i)); persist.favs(); render(); }
async function deleteTracks(ids) {
  if (!confirm(`Delete ${ids.length} track(s) from the library? (Your original files are not touched.)`)) return;
  const del = new Set(ids), playing = del.has(S.queue[S.qi]);
  for (const id of ids) { await idb.del('tracks', id); await idb.del('blobs', id); S.tracks.delete(id); S.favs.delete(id); S.sel.delete(id); bufCache.delete(id); }
  S.playlists.forEach(p => p.ids = p.ids.filter(i => !del.has(i)));
  const before = S.queue.slice(0, Math.max(S.qi, 0)).filter(i => !del.has(i)).length;
  S.queue = S.queue.filter(i => !del.has(i)); S.qi = playing ? -1 : S.queue.length ? before : -1;
  if (playing) { killNext(); killVoice(E.cur); E.cur = null; }
  persist.pl(); persist.favs(); trackChanged(); dataChanged();
}

/* ============ import / export ============ */
const dateStr = () => new Date().toISOString().slice(0, 10);
const bare = t => { const { art, ...r } = t; return r; };
function matcher() {
  const L = [...S.tracks.values()], bk = new Map(L.map(t => [t.key, t.id])), bf = new Map(L.map(t => [t.file.toLowerCase(), t.id])), ba = new Map(L.map(t => [`${t.artist} - ${t.title}`.toLowerCase(), t.id]));
  return e => bk.get(e.key) || bf.get((e.file || '').toLowerCase()) || ba.get((e.label || `${e.artist} - ${e.title}`).toLowerCase());
}
function parseM3U(txt) {
  let name = '', label = ''; const entries = [];
  for (const raw of txt.split(/\r?\n/)) {
    const l = raw.trim(); if (!l) continue;
    if (l.startsWith('#PLAYLIST:')) name = l.slice(10).trim();
    else if (l.startsWith('#EXTINF:')) label = l.slice(l.indexOf(',') + 1).trim();
    else if (l[0] !== '#') { const b = l.split(/[\\/]/).pop(); let file = b; try { file = decodeURIComponent(b); } catch {} entries.push({ file, label }); label = ''; }
  }
  return { name, entries };
}
function listToPlaylist(name, entries) {
  const find = matcher(), ids = entries.map(find).filter(Boolean);
  const p = newPlaylist(name || 'Imported', ids); render(); toast(`Imported “${p.name}”: matched ${ids.length}/${entries.length} tracks`);
}
async function importBackup(d) {
  const idMap = {}, byKey = new Map([...S.tracks.values()].map(t => [t.key, t]));
  for (const r of [...(d.tracks || []), ...(d.ghosts || [])]) {
    const t = byKey.get(r.key);
    if (t) { idMap[r.id] = t.id; Object.assign(t, r, { id: t.id, added: t.added, art: t.art }); await idb.put('tracks', t); }
    else S.ghosts[r.key] = r;                            // applied automatically when that file is added later
  }
  (d.playlists || []).forEach(p => { const ids = p.ids.map(i => idMap[i] || i); if (!S.playlists.some(x => x.name === p.name && x.ids.join() === ids.join())) S.playlists.push({ id: uid(), name: p.name, ids }); });
  (d.favs || []).forEach(i => S.favs.add(idMap[i] || i));
  if (d.opt) { Object.assign(S.opt, d.opt); applyOpt(); }
  persist.pl(); persist.favs(); persist.ghosts(); persist.opt(); dataChanged();
  toast(`Backup restored. ${Object.keys(S.ghosts).length} track(s) will relink when you re-add their files.`);
}
$('#expBackup').onclick = () => download(`player-backup-${dateStr()}.json`, JSON.stringify({
  app: 'localplayer', version: 1, exported: new Date().toISOString(), tracks: [...S.tracks.values()].map(bare), ghosts: Object.values(S.ghosts), playlists: S.playlists, favs: [...S.favs], opt: S.opt }, null, 1), 'application/json');
const shownTracks = () => S.shown.map(id => S.tracks.get(id)).filter(Boolean);
const listName = () => $('#viewTitle').textContent;
$('#expM3u').onclick = () => download(`${listName()}.m3u8`, '#EXTM3U\n#PLAYLIST:' + listName() + '\n' + shownTracks().map(t => `#EXTINF:${Math.round(t.duration) || -1},${t.artist ? t.artist + ' - ' : ''}${t.title}\n${t.file}`).join('\n') + '\n', 'audio/x-mpegurl');
$('#expJson').onclick = () => download(`${listName()}.json`, JSON.stringify({ app: 'localplayer', type: 'playlist', name: listName(), tracks: shownTracks().map(t => ({ key: t.key, file: t.file, title: t.title, artist: t.artist, album: t.album, duration: t.duration })) }, null, 1), 'application/json');
$('#impIn').onchange = async e => {
  for (const f of e.target.files) {
    const txt = await f.text(), base = f.name.replace(/\.[^.]+$/, '');
    try {
      if (/\.m3u8?$/i.test(f.name)) { const m = parseM3U(txt); listToPlaylist(m.name || base, m.entries); }
      else { const d = JSON.parse(txt); if (d.type === 'playlist') listToPlaylist(d.name || base, d.tracks || []); else if (d.tracks) await importBackup(d); else toast('Unrecognized JSON'); }
    } catch (err) { console.error(err); toast('Import failed: ' + err.message); }
  }
  e.target.value = '';
};

/* ============ events ============ */
$('#fileIn').onchange = e => { addFiles(e.target.files); e.target.value = ''; };
$('#dirIn').onchange = e => { addFiles(e.target.files); e.target.value = ''; };
$('#nav').onclick = e => { const b = e.target.closest('[data-v]'); if (!b) return; S.view = b.dataset.v; S.sel.clear(); render(); };
$('#newPl').onclick = () => { const p = newPlaylist(prompt('Playlist name?')); if (p) { S.view = 'pl:' + p.id; render(); } };
$('#plRename').onclick = () => { const p = curPl(), n = prompt('New name?', p.name); if (n?.trim()) { p.name = n.trim(); persist.pl(); render(); } };
$('#plDelete').onclick = () => { const p = curPl(); if (confirm(`Delete playlist “${p.name}”?`)) { S.playlists = S.playlists.filter(x => x !== p); persist.pl(); S.view = 'library'; render(); } };
$('#filters').addEventListener('input', e => { const k = e.target.dataset.k; if (k) { S.filt[k] = e.target.value; render(); } });
$('#clearF').onclick = () => { Object.keys(S.filt).forEach(k => S.filt[k] = ''); $('#filters input').value = ''; renderFacets(); render(); };
$('#selAll').onclick = () => { S.shown.forEach(id => S.sel.add(id)); render(); };
$('#selMissing').onclick = () => { S.shown.forEach(id => { const t = S.tracks.get(id); if (!t.artist || !t.album || !t.genre || !t.year) S.sel.add(id); }); render(); toast(`${S.sel.size} tracks with missing metadata selected`); };
$('#bulk').onclick = e => {
  const b = e.target.closest('[data-b]'); if (!b) return; const ids = [...S.sel];
  ({ edit: openEdit, play: () => playList(ids, S.opt.shuffle ? rnd(ids.length) : 0), next: () => playNext(ids), queue: () => addQueue(ids),
     fav: () => toggleFav(ids), del: () => deleteTracks(ids), clear: () => { S.sel.clear(); render(); } })[b.dataset.b]();
};
$('#bulkPl').onchange = e => {
  let v = e.target.value; const ids = [...S.sel];
  if (v === '__new') { const p = newPlaylist(prompt('Playlist name?')); v = p ? p.id : ''; }
  if (v) addToPlaylist(v, ids); updateBulk(); renderNav();
};
const playRow = row => S.view === 'queue' ? startTrack(+row.dataset.i) : playList(S.shown, +row.dataset.p);
$('#list').addEventListener('click', e => {
  const row = e.target.closest('.row[data-id]'); if (!row) return; const id = row.dataset.id;
  if (e.target.classList.contains('sel')) { e.target.checked ? S.sel.add(id) : S.sel.delete(id); updateBulk(); return; }
  const b = e.target.closest('button'); if (!b) return;
  ({ play: () => playRow(row), fav: () => toggleFav([id]), next: () => playNext([id]), add: () => addQueue([id]),
     rm: () => { const i = +row.dataset.i; if (S.view === 'queue') { if (i === S.qi) return toast("Can't remove the playing track"); S.queue.splice(i, 1); if (i < S.qi) S.qi--; afterQueueEdit(); } else { curPl().ids.splice(i, 1); persist.pl(); render(); } } })[b.dataset.a]();
});
$('#list').addEventListener('dblclick', e => { const row = e.target.closest('.row[data-id]'); if (row && !e.target.closest('button,input')) playRow(row); });
let dragI = null;                                        // drag-reorder (queue, or an unfiltered playlist)
$('#list').addEventListener('dragstart', e => { const r = e.target.closest('.row[data-id]'); if (!r) return; dragI = +r.dataset.i; e.dataTransfer.effectAllowed = 'move'; e.dataTransfer.setData('text/plain', ''); r.classList.add('drag'); });
$('#list').addEventListener('dragover', e => { if (dragI == null) return; e.preventDefault(); $$('.row.over').forEach(x => x.classList.remove('over')); e.target.closest('.row[data-id]')?.classList.add('over'); });
$('#list').addEventListener('drop', e => { e.preventDefault(); const r = e.target.closest('.row[data-id]'); if (r && dragI != null) moveItem(dragI, +r.dataset.i); dragI = null; });
$('#list').addEventListener('dragend', () => { dragI = null; $$('.row.drag,.row.over').forEach(x => x.classList.remove('drag', 'over')); });

$('#bPlay').onclick = togglePlay; $('#bNext').onclick = next; $('#bPrev').onclick = prev; $('#bShuf').onclick = toggleShuffle;
$('#bRep').onclick = () => { S.opt.repeat = { off: 'all', all: 'one', one: 'off' }[S.opt.repeat]; persist.opt(); reschedule(); syncCtl(); };
$('#seek').oninput = e => { seeking = true; if (E.cur) $('#tCur').textContent = fmt(e.target.value / 1000 * E.cur.buf.duration); };
$('#seek').onchange = e => { if (E.cur) seekTo(e.target.value / 1000 * E.cur.buf.duration); seeking = false; };
$('#volume').oninput = e => { S.opt.vol = +e.target.value; master.gain.value = S.opt.vol; persist.opt(); };
$('#cf').oninput = e => { S.opt.cf = +e.target.value; $('#cfVal').textContent = S.opt.cf + 's'; persist.opt(); reschedule(); };
document.addEventListener('keydown', e => { if (e.code === 'Space' && !/INPUT|SELECT|TEXTAREA|BUTTON/.test(e.target.tagName)) { e.preventDefault(); togglePlay(); } });
function applyOpt() { master.gain.value = S.opt.vol; $('#volume').value = S.opt.vol; $('#cf').value = S.opt.cf; $('#cfVal').textContent = S.opt.cf + 's'; syncCtl(); }

/* ============ init: restore everything from IndexedDB ============ */
(async () => {
  try {
    const [tr, pl, fv, gh, op, q] = await Promise.all([idb.all('tracks'), idb.get('kv', 'playlists'), idb.get('kv', 'favs'), idb.get('kv', 'ghosts'), idb.get('kv', 'opt'), idb.get('kv', 'queue')]);
    tr.forEach(t => { t.tags ||= []; S.tracks.set(t.id, t); });
    S.playlists = pl || []; S.favs = new Set(fv || []); S.ghosts = gh || {}; Object.assign(S.opt, op || {});
    if (q) { S.queue = q.ids.filter(id => S.tracks.has(id)); S.qi = S.queue.length ? Math.min(Math.max(q.qi, 0), S.queue.length - 1) : -1; }
    if (navigator.storage?.persist) navigator.storage.persist();   // ask the browser not to evict the library
  } catch (e) { console.error(e); toast('Storage unavailable: nothing will be remembered'); }
  applyOpt(); dataChanged(); trackChanged();
})();
