//line common.gw:96
package bdd

import (
	"fmt"
	"math/big"
	"math/rand/v2"
	"runtime"
	"sync"
)

//line common.gw:131
const (
	null    = int32(0)       // not a node
	botsink = int32(1)       // the function that's always 0
	topsink = int32(2)       // the function that's always 1
	maxLvl  = int32(1) << 30 // level of the sinks: below every variable
)

type node struct {
	lo, hi int32 // where to go when $x_v=0$ and when $x_v=1$
	xref   int32 // reference count minus 1; negative if the node is dead
	lvl    int32 // level of the variable that this node tests
}

//line common.gw:151
type base struct {
	mem   []node // where the nodes live; |mem[0]| isn't used
	avail int32  // head of the list of nodes available for reuse
	total int    // this many nodes are in use (including the two sinks)
	dead  int    // and this many of them are dead

//line common.gw:232
	vars []variable // one for each level
	vmap []int32    // the level that goes with a given name

//line common.gw:371
	timer uint64 // how often |uniqueFind| has wanted a new node
	zdd   bool   // do we use the reduction rule for ZDDs?

//line common.gw:475
	cache   []memo // results already computed
	cmask   int32  // |len(cache)-1|
	inserts int    // the number of insertions
	thresh  int    // double the cache after this many insertions

//line common.gw:736
	ext     map[int32]int32 // the number of outside handles for each node
	mu      sync.Mutex      // guards the waiting list below
	pending []int32         // notes left by the cleanup hooks

//line common.gw:843
	gcs int // the number of garbage collections so far

//line common.gw:848
	totalvars int32 // the number of variables now in use
	first     int32 // the level of the topmost one

//line common.gw:870
	stamp    uint32 // the number of compositions done or prepared
	stampChg bool   // has the stamp changed since the last composition?

//line common.gw:157
}

//line common.gw:218
type variable struct {
	proj     int32   // the projection function $x_v$
	repl     int32   // the replacement function $y_v$ (BDD only)
	taut     int32   // the node that's tautologous from here down (ZDD only)
	elt      int32   // the elementary family $e_v$ (ZDD only)
	tab      []int32 // the unique table; its length is a power of 2
	free     int     // the number of vacant slots in it
	name     int32   // the user's name for this variable
	stamp    uint32  // time stamp for composition
	aux      int32   // mark used by the sifting algorithm
	up, down int32   // the neighboring active levels, when reordering
}

//line common.gw:365
const (
	timerInterval = 1024 // look at the housekeeping this often
	deadFraction  = 8    // sweep if more than one in this many is dead
)

//line common.gw:467
type memo struct {
	f, g, h int32 // the operands and the operation code
	r       int32 // the result; |null| if this slot is empty
}

const maxBinop = 15 // codes up to this one are binary operations

//line common.gw:507
const (
	minCacheSlots = 1 << 8
	maxCacheSlots = 1 << 24

//line common.gw:510
)

//line common.gw:727
type Func struct{ h *handle }

type handle struct {
	b  *base
	p  int32
	cl runtime.Cleanup
}

//line common.gw:880
type Stats struct {
	Nodes       int // nodes in use (including the two sinks)
	Dead        int // the dead ones among them
	Vars        int // variables that have been created
	CacheSlots  int // slots in the cache
	Collections int // garbage collections so far
}

//line common.gw:163
func (b *base) reserveNode() int32 {
	p := b.avail
	if p != null {
		b.avail = b.mem[p].xref
	} else {
		p = int32(len(b.mem))
		b.mem = append(b.mem, node{})
	}
	b.total++
	return p
}

func (b *base) freeNode(p int32) {
	b.mem[p].xref = b.avail
	b.avail = p
	b.total--
}

//line common.gw:184
func (b *base) init(zdd bool) {
	b.zdd = zdd
	b.mem = make([]node, 3, 64)
	b.mem[botsink] = node{lo: botsink, hi: botsink, lvl: maxLvl}
	b.mem[topsink] = node{lo: topsink, hi: topsink, lvl: maxLvl}
	b.total = 2
	b.ext = make(map[int32]int32)
	b.cacheInit()
}

//line common.gw:241
func (b *base) newLevel(v int32) {
	for int32(len(b.vars)) <= v {
		b.vars = append(b.vars, variable{name: -1})
	}
	if b.vars[v].tab == nil {
		b.vars[v].tab = make([]int32, 2)
		b.vars[v].free = 2
	}
}

func (b *base) level(name int32) int32 {
	for int32(len(b.vmap)) <= name {
		b.vmap = append(b.vmap, int32(len(b.vmap)))
	}
	return b.vmap[name]
}

//line common.gw:266
const (
	mulA = 0x9E3779B1 // $2^{32}/\phi$, a multiplier from the golden ratio
	mulB = 0x85EBCA77
	mulC = 0xC2B2AE35

//line common.gw:270
)

func hash2(l, h int32) uint32 {
	x := uint32(l)*mulA + uint32(h)*mulB
	return x ^ (x >> 16)
}

//line common.gw:293
func (b *base) uniqueFind(v, l, h int32) int32 {
	if b.zdd {
		if h == botsink {
			return l // |botsink| is immortal, so no count needs fixing
		}
	} else if l == h {
		if l > topsink {
			b.mem[l].xref--
		}
		return l
	}
	for {
		tab := b.vars[v].tab
		mask := int32(len(tab)) - 1
		k := int32(hash2(l, h)) & mask

//line common.gw:318
		for {
			p := tab[k]
			if p == null {
				break
			}
			if b.mem[p].lo == l && b.mem[p].hi == h {
				if b.mem[p].xref < 0 {
					b.dead--
					b.mem[p].xref = 0
					return p
				}
				if l > topsink {
					b.mem[l].xref--
				}
				if h > topsink {
					b.mem[h].xref--
				}
				b.mem[p].xref++
				return p
			}
			k = (k + 1) & mask
		}

//line common.gw:309

//line common.gw:348
		b.timer++
		if b.timer%timerInterval == 0 && b.dead > b.total/deadFraction {
			b.collectGarbage(false)
			continue
		}
		if b.vars[v].free-1 <= len(tab)/4 {
			b.resizeTable(v, 2*len(tab))
			continue
		}
		p := b.reserveNode()
		tab[k] = p
		b.vars[v].free--
		b.mem[p] = node{lo: l, hi: h, xref: 0, lvl: v}
		return p

//line common.gw:310
	}
}

//line common.gw:381
func (b *base) resizeTable(v int32, m int) {
	if m < 2 {
		m = 2
	}
	old := b.vars[v].tab
	tab := make([]int32, m)
	mask := int32(m - 1)
	n := 0
	for _, p := range old {
		if p == null {
			continue
		}
		k := int32(hash2(b.mem[p].lo, b.mem[p].hi)) & mask
		for tab[k] != null {
			k = (k + 1) & mask
		}
		tab[k] = p
		n++
	}
	b.vars[v].tab, b.vars[v].free = tab, m-n
}

//line common.gw:413
func (b *base) tablePurge(v int32) {
	tab := b.vars[v].tab
	if tab == nil {
		return
	}
	n, del := 0, 0
	for k, p := range tab {
		switch {
		case p == null:
		case b.mem[p].xref < 0:
			b.freeNode(p)
			b.dead--
			tab[k] = null
			del++
		default:
			n++
		}
	}
	m := len(tab)
	for m > 2 && m/8 >= n {
		m /= 2
	}
	if del > 0 || m != len(tab) {
		b.resizeTable(v, m)
	}
}

//line common.gw:490
func (b *base) chooseCacheSize(items int) int {
	m, live := minCacheSlots, b.total-b.dead
	for 4*m < live && m < maxCacheSlots {
		m <<= 1
	}
	for m < 4*items && m < maxCacheSlots {
		m <<= 1
	}
	return m
}

func (b *base) cacheInit() {
	b.resizeCache(b.chooseCacheSize(0))
}

//line common.gw:520
func (b *base) resizeCache(m int) {
	old := b.cache
	b.cache, b.cmask = make([]memo, m), int32(m-1)
	n := 0
	for i := range old {
		if old[i].r != null {
			b.cache[b.cacheSlot(old[i].f, old[i].g, old[i].h)] = old[i]
			n++
		}
	}
	b.inserts, b.thresh = n, 1+m/2
}

func (b *base) cacheSlot(f, g, h int32) int32 {
	x := uint32(f)*mulA + uint32(g)*mulB + uint32(h)*mulC
	return int32(x^(x>>16)) & b.cmask
}

//line common.gw:542
func (b *base) cacheLookup(f, g, h int32) int32 {
	m := &b.cache[b.cacheSlot(f, g, h)]
	r := m.r
	if r == null || m.f != f || m.g != g || m.h != h {
		return null
	}
	if r > topsink {
		if b.mem[r].xref < 0 {
			b.revive(r)
		} else {
			b.mem[r].xref++
		}
	}
	return r
}

func (b *base) cacheInsert(f, g, h, r int32) {
	b.inserts++
	if b.inserts >= b.thresh && len(b.cache) < maxCacheSlots {
		b.resizeCache(2 * len(b.cache))
	}
	b.cache[b.cacheSlot(f, g, h)] = memo{f, g, h, r}
}

//line common.gw:570
func (b *base) isDead(p int32) bool {
	return p > topsink && b.mem[p].xref < 0
}

func (b *base) cachePurge() {
	items := 0
	for i := range b.cache {
		m := &b.cache[i]
		if m.r == null {
			continue
		}
		if b.staleMemo(m) {
			m.r = null
		} else {
			items++
		}
	}
	if n := b.chooseCacheSize(items); n < len(b.cache) {
		b.resizeCache(n)
	} else {
		b.inserts = items
	}
}

//line common.gw:600
func (b *base) staleMemo(m *memo) bool {
	if b.isDead(m.r) || b.isDead(m.f) {
		return true
	}
	if m.h == 0 {
		return m.g != int32(b.vars[b.mem[m.f].lvl].stamp)
	}
	return b.isDead(m.g) || (m.h > maxBinop && b.isDead(m.h>>4))
}

func (b *base) clearCache() {
	clear(b.cache)
	b.inserts = 0
}

//line common.gw:619
func (b *base) memo(f, g, h, r int32) int32 {
	b.cacheInsert(f, g, h, r)
	return r
}

//line common.gw:631
func ternKey(h, op int32) int32 { return h<<4 | op }

//line common.gw:645
func (b *base) ref(p int32) {
	if p > topsink {
		b.mem[p].xref++
	}
}

func (b *base) deref(p int32) {
	if p <= topsink {
		return // sinks are immortal
	}
	if b.mem[p].xref == 0 {
		b.kill(p)
	} else {
		b.mem[p].xref--
	}
}

//line common.gw:668
func (b *base) kill(p int32) {
	for {
		b.mem[p].xref = -1
		b.dead++
		if q := b.mem[p].lo; q > topsink {
			if b.mem[q].xref == 0 {
				b.kill(q)
			} else {
				b.mem[q].xref--
			}
		}
		if p = b.mem[p].hi; p <= topsink {
			return
		}
		if b.mem[p].xref != 0 {
			b.mem[p].xref--
			return
		}
	}
}

//line common.gw:693
func (b *base) revive(p int32) {
	for {
		b.mem[p].xref = 0
		b.dead--
		if q := b.mem[p].lo; q > topsink {
			if b.mem[q].xref < 0 {
				b.revive(q)
			} else {
				b.mem[q].xref++
			}
		}
		if p = b.mem[p].hi; p <= topsink {
			return
		}
		if b.mem[p].xref >= 0 {
			b.mem[p].xref++
			return
		}
	}
}

//line common.gw:744
func (b *base) wrap(p int32) Func {
	h := &handle{b: b, p: p}
	if p > topsink {
		b.ext[p]++
		h.cl = runtime.AddCleanup(h, b.release, p)
	}
	return Func{h}
}

func (b *base) release(p int32) {
	b.mu.Lock()
	b.pending = append(b.pending, p)
	b.mu.Unlock()
}

//line common.gw:762
func (b *base) drain() {
	b.mu.Lock()
	pend := b.pending
	b.pending = nil
	b.mu.Unlock()
	for _, p := range pend {
		b.unext(p)
	}
}

func (b *base) unext(p int32) {
	b.ext[p]--
	if b.ext[p] == 0 {
		delete(b.ext, p)
	}
	b.deref(p)
}

//line common.gw:788
func (b *base) node(f Func) int32 {
	switch {
	case f.h == nil || f.h.b == nil:
		panic("bdd: function used after it was freed")
	case f.h.b != b:
		panic("bdd: function belongs to a different base")
	}
	return f.h.p
}

func (f Func) Equal(g Func) bool {
	return f.h != nil && g.h != nil && f.h.b == g.h.b && f.h.p == g.h.p
}

//line common.gw:807
func (f Func) Free() {
	h := f.h
	if h == nil || h.b == nil {
		return
	}
	b, p := h.b, h.p
	h.b, h.p = nil, null
	if p > topsink {
		h.cl.Stop()
		b.drain()
		b.unext(p)
	}
}

//line common.gw:829
func (b *base) collectGarbage(all bool) {
	b.gcs++
	if all {
		b.clearCache()
		b.resetStamps()
	} else {
		b.cachePurge()
	}
	for v := range b.vars {
		b.tablePurge(int32(v))
	}
}

//line common.gw:855
func (b *base) resetStamps() {
	if len(b.vars) == 0 || b.vars[0].stamp == 0 {
		b.stamp, b.stampChg = 0, false
		return
	}
	b.stamp, b.stampChg = 1, true
	for v := range b.vars {
		if b.vars[v].stamp == 0 {
			break
		}
		b.vars[v].stamp = 1
	}
}

//line common.gw:889
func (b *base) Stats() Stats {
	s := Stats{Nodes: b.total, Dead: b.dead,
		CacheSlots: len(b.cache), Collections: b.gcs}
	for v := range b.vars {
		if b.vars[v].tab != nil {
			s.Vars++
		}
	}
	return s
}

func (s Stats) String() string {
	return fmt.Sprintf("nodes: %d (%d dead), variables: %d, cache slots: %d, collections: %d",
		s.Nodes, s.Dead, s.Vars, s.CacheSlots, s.Collections)
}

//line common.gw:916
func (b *base) levels() []int32 {
	out := make([]int32, 0, len(b.vars))
	for v := range b.vars {
		if b.vars[v].tab != nil {
			out = append(out, int32(v))
		}
	}
	return out
}

//line common.gw:930
func (b *base) ranks() []int32 {
	rk := make([]int32, len(b.vars)+1)
	n := int32(0)
	for v := range b.vars {
		rk[v] = n
		if b.vars[v].tab != nil {
			n++
		}
	}
	rk[len(b.vars)] = n
	return rk
}

func rankOf(rk []int32, lvl int32) int32 {
	if int(lvl) >= len(rk)-1 {
		return rk[len(rk)-1] // a sink
	}
	return rk[lvl]
}

//line common.gw:954
func (b *base) reach(p int32, seen map[int32]bool) {
	if seen[p] {
		return
	}
	seen[p] = true
	if p > topsink {
		b.reach(b.mem[p].lo, seen)
		b.reach(b.mem[p].hi, seen)
	}
}

//line common.gw:972
func randBelow(rnd *rand.Rand, n *big.Int) *big.Int {
	k := n.BitLen()
	buf := make([]byte, (k+7)/8)
	x := new(big.Int)
	for {
		for i := range buf {
			buf[i] = byte(rnd.Uint32())
		}
		x.SetBytes(buf)
		x.Rsh(x, uint(8*len(buf)-k))
		if x.Cmp(n) < 0 {
			return x
		}
	}
}

//line common.gw:1004
func (b *base) Check() error {
	b.drain()
	want := make(map[int32]int32)

//line common.gw:1023
	for p, n := range b.ext {
		want[p] += n
	}
	for v := range b.vars {
		for _, q := range [3]int32{b.vars[v].proj, b.vars[v].repl, b.vars[v].elt} {
			if q > topsink {
				want[q]++
			}
		}
	}
	if len(b.vars) > 0 && b.vars[0].taut > topsink {
		want[b.vars[0].taut]++ // each of the others is held by the one above it
	}

//line common.gw:1008

//line common.gw:1042
	seen := make(map[[3]int32]bool)
	total, dead := 2, 0
	for v := range b.vars {
		for _, p := range b.vars[v].tab {
			if p == null {
				continue
			}
			total++
			nd := &b.mem[p]
			if nd.lvl != int32(v) {
				return fmt.Errorf("node %d is in the table for level %d, but its lvl is %d", p, v, nd.lvl)
			}
			key := [3]int32{int32(v), nd.lo, nd.hi}
			if seen[key] {
				return fmt.Errorf("node (%d,%d,%d) appears twice", v, nd.lo, nd.hi)
			}
			seen[key] = true
			if err := b.checkShape(p); err != nil {
				return err
			}
			if nd.xref < 0 {
				dead++
			} else {

//line common.gw:1071
				if nd.lo > topsink {
					want[nd.lo]++
				}
				if nd.hi > topsink {
					want[nd.hi]++
				}

//line common.gw:1066
			}
		}
	}

//line common.gw:1009

//line common.gw:1115
	for p := range seen {
		q := b.find(p[0], p[1], p[2])
		if n := want[q]; b.mem[q].xref < 0 && n != 0 {
			return fmt.Errorf("dead node %d has %d references", q, n)
		} else if b.mem[q].xref >= 0 && b.mem[q].xref != n-1 {
			return fmt.Errorf("xref of node %d should be %d, but it's %d",
				q, n-1, b.mem[q].xref)
		}
	}

//line common.gw:1131
	nfree := 0
	for p := b.avail; p != null; p = b.mem[p].xref {
		if nfree++; nfree >= len(b.mem) {
			return fmt.Errorf("the free nodes form a loop")
		}
	}
	if b.total+nfree != len(b.mem)-1 {
		return fmt.Errorf("%d nodes have leaked", len(b.mem)-1-b.total-nfree)
	}

//line common.gw:1125
	if total != b.total || dead != b.dead {
		return fmt.Errorf("there are %d nodes (%d dead), but the tally says %d (%d dead)",
			total, dead, b.total, b.dead)
	}

//line common.gw:1010
	return nil
}

//line common.gw:1084
func (b *base) checkShape(p int32) error {
	nd := &b.mem[p]
	switch {
	case b.zdd && nd.hi == botsink:
		return fmt.Errorf("hi of ZDD node %d is botsink", p)
	case !b.zdd && nd.lo == nd.hi:
		return fmt.Errorf("lo and hi of BDD node %d are equal", p)
	case b.mem[nd.lo].lvl <= nd.lvl || b.mem[nd.hi].lvl <= nd.lvl:
		return fmt.Errorf("node %d violates the order of the levels", p)
	case b.find(nd.lvl, nd.lo, nd.hi) != p:
		return fmt.Errorf("node %d can't be found in its unique table", p)
	}
	return nil
}

func (b *base) find(v, l, h int32) int32 {
	tab := b.vars[v].tab
	mask := int32(len(tab)) - 1
	for k := int32(hash2(l, h)) & mask; tab[k] != null; k = (k + 1) & mask {
		if p := tab[k]; b.mem[p].lo == l && b.mem[p].hi == h {
			return p
		}
	}
	return null
}
