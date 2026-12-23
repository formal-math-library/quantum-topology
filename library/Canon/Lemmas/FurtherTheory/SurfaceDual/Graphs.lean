import Canon.Lemmas.DefectTQFT.Orbifold.Filling
import Mathlib.Data.Set.Card

/-!
# Circles and arcs of edges

A connected finite complex of edges in which every vertex has two neighbours is a sphere, and one
in which two vertices have one neighbour and all others have two is joined, relative to these two,
to the cone on them.  A vertex with two neighbours that are not joined by an edge is exchanged for
that edge, until three vertices, or the two ends, are left.

## Main definitions

* `FurtherTheory.SurfaceDual.IsGraph`: connected finite complexes of vertices and edges.

## Main results

* `FurtherTheory.SurfaceDual.IsGraph.isSphere`: circles.
* `FurtherTheory.SurfaceDual.IsGraph.keepChain`: arcs.
-/

open Finset Pachner DefectTQFT

namespace FurtherTheory.SurfaceDual

variable {V : Type*} [DecidableEq V]

/-- The neighbours of a vertex. -/
def neighbours (L : Set (Finset V)) (x : V) : Set V := {y | y ≠ x ∧ {x, y} ∈ L}

/-- A finite complex of vertices and edges on which a property that spreads along the edges is
shared by all vertices. -/
structure IsGraph (L : Set (Finset V)) : Prop extends IsFiniteComplex L where
  /-- A face has at most two vertices. -/
  card_le : ∀ t ∈ L, t.card ≤ 2
  /-- A property that spreads along the edges is shared by all vertices. -/
  spread : ∀ F : V → Prop, (∀ x, F x → ∀ y ∈ neighbours L x, F y) →
    ∀ x y, {x} ∈ L → {y} ∈ L → F x → F y

variable {L : Set (Finset V)} {u a b : V}

theorem mem_neighbours_comm {x y : V} (h : y ∈ neighbours L x) : x ∈ neighbours L y :=
  ⟨h.1.symm, pair_comm x y ▸ h.2⟩

theorem subset_pair (hL : IsFiniteComplex L) (hn : neighbours L u = {a, b}) {t : Finset V}
    (hu : u ∉ t) (hm : {u} ∪ t \ {a, b} ∈ L) : t ⊆ {a, b} := fun x hx => by
  by_contra hx'
  have : x ∈ neighbours L u := ⟨fun e => hu (e ▸ hx), hL.mem_of_subset hm
    (insert_subset_insert _ (singleton_subset_iff.2 (mem_sdiff.2 ⟨hx, hx'⟩)))⟩
  rw [hn] at this
  exact hx' (by simpa using this)

namespace IsGraph

/-- The faces after a vertex with two neighbours has been exchanged for the edge between them. -/
theorem mem_contract (h : IsGraph L) (hn : neighbours L u = {a, b}) {t : Finset V} :
    t ∈ exchange L {u} {a, b} ↔ u ∉ t ∧ (t ∈ L ∨ t ⊆ {a, b}) := by
  have ha : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
  rw [mem_exchange, singleton_subset_iff]
  refine and_congr_right fun hu => or_congr_right ⟨subset_pair h.toIsFiniteComplex hn hu,
    fun hs => ?_⟩
  rw [sdiff_eq_empty_iff_subset.2 hs]
  exact h.mem_of_subset ha.2 (by simp)

/-- A vertex can be exchanged for the missing edge between its two neighbours. -/
theorem isExchange (h : IsGraph L) (hn : neighbours L u = {a, b}) (hab : ({a, b} : Finset V) ∉ L) :
    IsExchange L {u} {a, b} := by
  have ha : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
  have hb : b ∈ neighbours L u := hn ▸ Set.mem_insert_of_mem a rfl
  refine ⟨singleton_nonempty u, insert_nonempty _ _, ?_, h.mem_of_subset ha.2 (by simp), hab,
    fun t hd hq hm => ?_⟩
  · simp [ha.1.symm, hb.1.symm]
  · have hs := subset_pair h.toIsFiniteComplex hn (disjoint_singleton_left.1 hd) hm
    obtain ⟨x, hx, hxt⟩ := not_subset.1 hq
    rcases mem_insert.1 hx with rfl | hx
    · exact h.mem_of_subset hb.2 (insert_subset_insert _ ((subset_insert_iff_of_notMem hxt).1 hs))
    · rw [mem_singleton] at hx
      subst hx
      rw [pair_comm] at hs
      exact h.mem_of_subset ha.2 (insert_subset_insert _ ((subset_insert_iff_of_notMem hxt).1 hs))

/-- The neighbours after the exchange are as many as before. -/
theorem ncard_neighbours_contract (h : IsGraph L) (hne : a ≠ b) (hn : neighbours L u = {a, b})
    (hab : ({a, b} : Finset V) ∉ L) {x : V} (hx : x ≠ u) :
    (neighbours (exchange L {u} {a, b}) x).ncard = (neighbours L x).ncard := by
  have key : ∀ {a b : V}, a ≠ b → neighbours L u = {a, b} → ({a, b} : Finset V) ∉ L →
      neighbours (exchange L {u} {a, b}) a = insert b (neighbours L a \ {u}) := by
    intro a b hne hn hab
    have ha : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
    have hb : b ∈ neighbours L u := hn ▸ Set.mem_insert_of_mem a rfl
    ext y
    simp only [neighbours, h.mem_contract hn, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, mem_insert, mem_singleton, not_or, insert_subset_iff,
      singleton_subset_iff, true_or, true_and]
    constructor
    · rintro ⟨h1, ⟨-, h2⟩, h3 | h3⟩
      exacts [Or.inr ⟨⟨h1, h3⟩, Ne.symm h2⟩, Or.inl (h3.resolve_left h1)]
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      exacts [⟨hne.symm, ⟨ha.1.symm, hb.1.symm⟩, Or.inr (Or.inr rfl)⟩,
        ⟨h1, ⟨ha.1.symm, Ne.symm h3⟩, Or.inl h2⟩]
  have hcard : ∀ {a b : V}, a ≠ b → neighbours L u = {a, b} → ({a, b} : Finset V) ∉ L →
      (neighbours (exchange L {u} {a, b}) a).ncard = (neighbours L a).ncard :=
    fun {a b} hne hn hab => by
      rw [key hne hn hab]
      exact Set.ncard_exchange (fun hm => hab hm.2)
        (mem_neighbours_comm (hn ▸ Set.mem_insert a _))
  rcases eq_or_ne x a with rfl | hxa
  · exact hcard hne hn hab
  rcases eq_or_ne x b with rfl | hxb
  · rw [pair_comm]
    exact hcard hne.symm (hn.trans (Set.pair_comm _ _)) (pair_comm a x ▸ hab)
  congr 1
  ext y
  simp only [neighbours, h.mem_contract hn, Set.mem_ofPred_eq, mem_insert, mem_singleton, not_or,
    insert_subset_iff, hxa, hxb, or_self, false_and, or_false]
  refine and_congr_right fun hy => ⟨And.right, fun hm => ⟨⟨hx.symm, fun e => ?_⟩, hm⟩⟩
  have : x ∈ neighbours L u := ⟨hx, by rw [pair_comm, e]; exact hm⟩
  rw [hn] at this
  exact this.elim hxa hxb

/-- The exchange leaves a graph. -/
theorem contract (h : IsGraph L) (hn : neighbours L u = {a, b}) :
    IsGraph (exchange L {u} {a, b}) where
  toIsFiniteComplex := h.toIsFiniteComplex.exchange (singleton_nonempty u) _
  card_le t ht := ((h.mem_contract hn).1 ht).2.elim (h.card_le t) fun hs =>
    (card_le_card hs).trans card_le_two
  spread F hF x y hx hy hFx := by
    have ha : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
    have hb : b ∈ neighbours L u := hn ▸ Set.mem_insert_of_mem a rfl
    have hmem : ∀ {z}, {z} ∈ exchange L {u} {a, b} → z ≠ u ∧ {z} ∈ L := fun {z} hz => by
      obtain ⟨h1, h2 | h2⟩ := (h.mem_contract hn).1 hz
      · exact ⟨fun e => h1 (mem_singleton.2 e.symm), h2⟩
      · refine ⟨fun e => h1 (mem_singleton.2 e.symm), ?_⟩
        rcases mem_insert.1 (singleton_subset_iff.1 h2) with rfl | h3
        · exact h.mem_of_subset ha.2 (by simp)
        · rw [mem_singleton.1 h3]
          exact h.mem_of_subset hb.2 (by simp)
    have hedge : ∀ {z w}, F z → z ≠ u → w ≠ u → w ≠ z → {z, w} ∈ L ∨ ({z, w} : Finset V) ⊆ {a, b} →
        F w := fun {z w} hz h1 h2 h3 h4 => hF z hz w
      ⟨h3, (h.mem_contract hn).2 ⟨by simp [h1.symm, h2.symm], h4⟩⟩
    have := h.spread (fun z => if z = u then F a else F z) (fun z hz w hw => ?_) x y (hmem hx).2
      (hmem hy).2 (by rwa [if_neg (hmem hx).1])
    · rwa [if_neg (hmem hy).1] at this
    · rcases eq_or_ne z u with rfl | hzu
      · rw [if_pos rfl] at hz
        rw [hn] at hw
        rcases hw with rfl | rfl
        · rwa [if_neg ha.1]
        · rw [if_neg hb.1]
          rcases eq_or_ne a w with rfl | hne
          · exact hz
          · exact hedge hz ha.1 hb.1 hne.symm (Or.inr subset_rfl)
      · rw [if_neg hzu] at hz
        rcases eq_or_ne w u with rfl | hwu
        · rw [if_pos rfl]
          have hz' := mem_neighbours_comm hw
          rw [hn] at hz'
          rcases eq_or_ne a z with rfl | hne
          · exact hz
          · exact hedge hz hzu ha.1 hne (Or.inr (by
              rw [show z = b from hz'.resolve_left hne.symm, pair_comm]))
        · rw [if_neg hwu]
          exact hedge hz hzu hwu hw.1 (Or.inl hw.2)

/-- The vertices after the exchange are the other ones. -/
theorem vertexSet_contract (h : IsGraph L) (hn : neighbours L u = {a, b}) :
    vertexSet (exchange L {u} {a, b}) = vertexSet L \ {u} := by
  have ha : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
  have hb : b ∈ neighbours L u := hn ▸ Set.mem_insert_of_mem a rfl
  ext z
  simp only [vertexSet, Set.mem_ofPred_eq, h.mem_contract hn, mem_singleton, Set.mem_sdiff,
    Set.mem_singleton_iff, singleton_subset_iff, mem_insert]
  constructor
  · rintro ⟨h1, h2 | rfl | rfl⟩
    exacts [⟨h2, Ne.symm h1⟩, ⟨h.mem_of_subset ha.2 (by simp), ha.1⟩,
      ⟨h.mem_of_subset hb.2 (by simp), hb.1⟩]
  · exact fun ⟨h1, h2⟩ => ⟨Ne.symm h2, Or.inl h1⟩

/-- Three vertices joined to each other, with two neighbours each, are all. -/
theorem mem_of_triangle (h : IsGraph L) (hn : neighbours L u = {a, b})
    (hab : ({a, b} : Finset V) ∈ L) (hne : a ≠ b) (ha : (neighbours L a).ncard ≤ 2)
    (hb : (neighbours L b).ncard ≤ 2) {x : V} (hx : {x} ∈ L) : x ∈ ({u, a, b} : Finset V) := by
  have hau : a ∈ neighbours L u := hn ▸ Set.mem_insert a _
  have hbu : b ∈ neighbours L u := hn ▸ Set.mem_insert_of_mem a rfl
  have key : ∀ {a b : V}, a ≠ b → a ∈ neighbours L u → b ∈ neighbours L u →
      ({a, b} : Finset V) ∈ L → (neighbours L a).ncard ≤ 2 → neighbours L a ⊆ {u, b} := by
    intro a b hne hau hbu hab ha
    obtain ⟨U, hU⟩ := h.bounded
    have hfin : (neighbours L a).Finite := U.finite_toSet.subset fun y hy => hU _ hy.2 (by simp)
    refine (Set.eq_of_subset_of_ncard_le (?_ : {u, b} ⊆ neighbours L a) ?_ hfin).ge
    · rintro y (rfl | rfl)
      exacts [mem_neighbours_comm hau, ⟨hne.symm, hab⟩]
    · rwa [Set.ncard_pair hbu.1.symm]
  refine h.spread (· ∈ ({u, a, b} : Finset V)) (fun z hz w hw => ?_) u x
    (h.mem_of_subset hau.2 (by simp)) hx (mem_insert_self u _)
  simp only [mem_insert, mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl
  · rw [hn] at hw
    exact Or.inr hw
  · rcases key hne hau hbu hab ha hw with e | e
    exacts [Or.inl e, Or.inr (Or.inr e)]
  · rcases key hne.symm hbu hau (pair_comm a z ▸ hab) hb hw with e | e
    exacts [Or.inl e, Or.inr (Or.inl e)]

/-- What an induction on the vertices needs of the exchange: fewer vertices, as many neighbours and
an exchange back. -/
theorem contract_spec (h : IsGraph L) (hne : a ≠ b) (hn : neighbours L u = {a, b})
    (hab : ({a, b} : Finset V) ∉ L) : ∃ L', IsGraph L' ∧ vertexSet L' = vertexSet L \ {u} ∧
      (∀ x ≠ u, (neighbours L' x).ncard = (neighbours L x).ncard) ∧
        IsExchange L' {a, b} {u} ∧ L = exchange L' {a, b} {u} :=
  have hE := h.isExchange hn hab
  ⟨_, h.contract hn, h.vertexSet_contract hn,
    fun _ hx => h.ncard_neighbours_contract hne hn hab hx, hE.symm h.toIsFiniteComplex,
    (hE.exchange_exchange h.toIsFiniteComplex).symm⟩

/-- **A circle is a sphere.** -/
theorem isSphere (h : IsGraph L) (hne : (vertexSet L).Nonempty)
    (h2 : ∀ x, {x} ∈ L → (neighbours L x).ncard = 2) : IsSphere 2 L := by
  induction hn : (vertexSet L).ncard generalizing L with
  | zero => exact absurd hn ((Set.ncard_pos h.finite_vertexSet).2 hne).ne'
  | succ n ih =>
    obtain ⟨u, hu⟩ := hne
    obtain ⟨a, b, hab, hu2⟩ := Set.ncard_eq_two.1 (h2 u hu)
    have ha : a ∈ neighbours L u := hu2 ▸ Set.mem_insert a _
    have hb : b ∈ neighbours L u := hu2 ▸ Set.mem_insert_of_mem a rfl
    have haL : {a} ∈ L := h.mem_of_subset ha.2 (by simp)
    have hbL : {b} ∈ L := h.mem_of_subset hb.2 (by simp)
    by_cases hm : ({a, b} : Finset V) ∈ L
    · have hcard : ({u, a, b} : Finset V).card = 2 + 1 :=
        card_eq_three.2 ⟨u, a, b, ha.1.symm, hb.1.symm, hab, rfl⟩
      convert isSphere_boundary hcard using 1
      ext t
      constructor
      · intro ht
        refine ⟨fun x hx => h.mem_of_triangle hu2 hm hab (h2 a haL).le (h2 b hbL).le
          (h.mem_of_subset ht (singleton_subset_iff.2 hx)), fun hs => ?_⟩
        have := (card_le_card hs).trans (h.card_le t ht)
        omega
      · rintro ⟨hs, hns⟩
        obtain ⟨x, hx, hxt⟩ := not_subset.1 hns
        have hs' : t ⊆ ({u, a, b} : Finset V).erase x := subset_erase.2 ⟨hs, hxt⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h.mem_of_subset hm (hs'.trans (erase_insert_subset _ _))
        · refine h.mem_of_subset hb.2 (hs'.trans fun y hy => ?_)
          simp only [mem_erase, mem_insert, mem_singleton] at hy ⊢
          exact hy.2.imp_right fun e => e.resolve_left hy.1
        · refine h.mem_of_subset ha.2 (hs'.trans fun y hy => ?_)
          simp only [mem_erase, mem_insert, mem_singleton] at hy ⊢
          exact hy.2.imp_right fun e => e.resolve_right hy.1
    · obtain ⟨L', h', hV, hN, hE, e⟩ := h.contract_spec hab hu2 hm
      have hmem : ∀ {x}, {x} ∈ L' → x ∈ vertexSet L \ {u} := fun {x} hx => hV ▸ hx
      obtain ⟨Δ, hΔ, hch⟩ := ih h' ⟨a, hV ▸ ⟨haL, ha.1⟩⟩
        (fun x hx => (hN x (hmem hx).2).trans (h2 x (hmem hx).1))
        (by rw [hV, Set.ncard_sdiff_singleton_of_mem hu, hn, Nat.add_sub_cancel])
      refine ⟨Δ, hΔ, hch.trans (e ▸ .of_exchange h'.toIsFiniteComplex hE fun d hd => ?_)⟩
      obtain rfl := Option.mem_some.1 hd
      refine ⟨by rw [card_pair hab, card_singleton], fun w hw _ hm' => card_eq_zero.1 ?_⟩
      have := h'.card_le _ hm'
      rw [card_union_of_disjoint hw, card_pair hab] at this
      omega

/-- **An arc is joined to the edge on its ends**, relative to these. -/
theorem keepChain_pair (h : IsGraph L) {x y : V} (hx : {x} ∈ L) (hy : {y} ∈ L)
    (hx1 : (neighbours L x).ncard = 1) (hy1 : (neighbours L y).ncard = 1)
    (h2 : ∀ z, {z} ∈ L → z ≠ x → z ≠ y → (neighbours L z).ncard = 2) :
    KeepChain (boundary {x, y}) {t | t ⊆ {x, y}} L := by
  induction hn : (vertexSet L).ncard generalizing L with
  | zero => exact absurd hn ((Set.ncard_pos h.finite_vertexSet).2 ⟨x, hx⟩).ne'
  | succ n ih =>
    by_cases hz : ∃ z, {z} ∈ L ∧ z ≠ x ∧ z ≠ y
    · obtain ⟨u, hu, hux, huy⟩ := hz
      obtain ⟨a, b, hab, hu2⟩ := Set.ncard_eq_two.1 (h2 u hu hux huy)
      have ha : a ∈ neighbours L u := hu2 ▸ Set.mem_insert a _
      have hb : b ∈ neighbours L u := hu2 ▸ Set.mem_insert_of_mem a rfl
      have hm : ({a, b} : Finset V) ∉ L := fun hm => by
        have hle : ∀ z, {z} ∈ L → (neighbours L z).ncard ≤ 2 := fun z hz => by
          rcases eq_or_ne z x with rfl | hzx
          · omega
          rcases eq_or_ne z y with rfl | hzy
          · omega
          · exact (h2 z hz hzx hzy).le
        have hxm := h.mem_of_triangle hu2 hm hab (hle a (h.mem_of_subset ha.2 (by simp)))
          (hle b (h.mem_of_subset hb.2 (by simp))) hx
        obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 hx1
        have key : ∀ {z}, z ∈ neighbours L x → z = c := fun {z} hz => by rwa [hc] at hz
        simp only [mem_insert, mem_singleton] at hxm
        rcases hxm with rfl | rfl | rfl
        · exact hux rfl
        · exact hb.1 ((key ⟨hab.symm, hm⟩).trans (key (mem_neighbours_comm ha)).symm)
        · exact ha.1 ((key ⟨hab, pair_comm a x ▸ hm⟩).trans (key (mem_neighbours_comm hb)).symm)
      obtain ⟨L', h', hV, hN, hE, e⟩ := h.contract_spec hab hu2 hm
      have hmem : ∀ {z}, {z} ∈ L' ↔ z ∈ vertexSet L \ {u} := fun {x} => hV ▸ Iff.rfl
      refine (ih h' (hmem.2 ⟨hx, hux.symm⟩) (hmem.2 ⟨hy, huy.symm⟩) ((hN x hux.symm).trans hx1)
        ((hN y huy.symm).trans hy1) (fun z hz h3 h4 => (hN z (hmem.1 hz).2).trans
          (h2 z (hmem.1 hz).1 h3 h4)) ?_).tail
          ⟨h'.toIsFiniteComplex, Or.inl ⟨{a, b}, {u}, hE, ?_, ?_, e⟩⟩
      · rw [hV, Set.ncard_sdiff_singleton_of_mem (s := vertexSet L) hu, hn, Nat.add_sub_cancel]
      · exact fun hs => absurd (card_lt_card hs) (by rw [card_pair hab]; exact card_le_two.not_gt)
      · exact fun hs => by simpa [hux, huy] using (mem_boundary.1 hs).1 (mem_singleton_self u)
    · push Not at hz
      have hsub : ∀ t ∈ L, t ⊆ {x, y} := fun t ht z hz' => by
        by_cases e : z = x
        · exact e ▸ mem_insert_self z _
        · exact mem_insert_of_mem (mem_singleton.2
            (hz z (h.mem_of_subset ht (singleton_subset_iff.2 hz')) e))
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 hx1
      have hcx : c ∈ neighbours L x := hc ▸ rfl
      have hxy : ({x, y} : Finset V) ∈ L := by
        rw [← hz c (h.mem_of_subset hcx.2 (by simp)) hcx.1]
        exact hcx.2
      rw [show L = {t | t ⊆ {x, y}} from
        Set.ext fun t => ⟨hsub t, fun ht => h.mem_of_subset hxy ht⟩]
      exact .refl

/-- **An arc is joined to the cone on its ends**, relative to these. -/
theorem exists_keepChain [Infinite V] (h : IsGraph L) {x y : V} (hx : {x} ∈ L) (hy : {y} ∈ L)
    (hx1 : (neighbours L x).ncard = 1) (hy1 : (neighbours L y).ncard = 1)
    (h2 : ∀ z, {z} ∈ L → z ≠ x → z ≠ y → (neighbours L z).ncard = 2) :
    ∃ d, (∀ s ∈ boundary {x, y}, d ∉ s) ∧
      KeepChain (boundary {x, y}) (coneOn d (boundary {x, y})) L := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({x, y} : Finset V)
  have hfin := isFiniteComplex_boundary (insert_nonempty x {y})
  have hcone : ∀ {t : Finset V}, d ∉ t → ({d} ∪ t ∈ coneOn d (boundary {x, y}) ↔ t ⊂ {x, y}) :=
    fun {t} ht => by rw [mem_coneOn, ← insert_eq, erase_insert ht]; rfl
  have hsub : ∀ {t : Finset V}, d ∉ t → {d} ∪ t \ {x, y} ∈ coneOn d (boundary {x, y}) →
      t ⊆ {x, y} := fun {t} ht hm z hz => by
    by_contra hz'
    exact hz' (((hcone fun h => ht (mem_sdiff.1 h).1).1 hm).subset (mem_sdiff.2 ⟨hz, hz'⟩))
  refine ⟨d, fun s hs hds => hd ((mem_boundary.1 hs).1 hds), .head ⟨isFiniteComplex_coneOn hfin d,
    Or.inl ⟨{d}, {x, y}, ⟨singleton_nonempty d, insert_nonempty _ _, disjoint_singleton_left.2 hd,
      ?_, ?_, fun t ht hn hm => ?_⟩, ?_,
      fun hs => (mem_boundary.1 hs).2 subset_rfl, ?_⟩⟩ (h.keepChain_pair hx hy hx1 hy1 h2)⟩
  · simpa [mem_coneOn] using hfin.empty_mem
  · rw [mem_coneOn, erase_eq_of_notMem hd]
    exact fun hs => (mem_boundary.1 hs).2 subset_rfl
  · have hdt := disjoint_singleton_left.1 ht
    exact (hcone hdt).2 ⟨hsub hdt hm, hn⟩
  · exact fun hs => hd ((mem_boundary.1 hs).1 (mem_singleton_self d))
  · ext t
    rw [mem_exchange, singleton_subset_iff]
    constructor
    · intro (hs : t ⊆ {x, y})
      refine ⟨fun h => hd (hs h), Or.inr ?_⟩
      rw [sdiff_eq_empty_iff_subset.2 hs, hcone (notMem_empty d)]
      exact (insert_nonempty x {y}).empty_ssubset
    · rintro ⟨hdt, hm | hm⟩
      · rw [mem_coneOn, erase_eq_of_notMem hdt] at hm
        exact (mem_boundary.1 hm).1
      · exact hsub hdt hm

end IsGraph

end FurtherTheory.SurfaceDual
