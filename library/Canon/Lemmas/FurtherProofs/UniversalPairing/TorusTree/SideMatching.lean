/-
Matchings of the two sides of tori in a common completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinMatching

/-!
# Matchings of the two sides of tori

Two parts of closed manifolds are cut along tori, and their groups have a common completion.  In it
the marks next to the tori and the pieces at the tori correspond, and the vertices of the trees are
matched.  A piece at a torus sees the marks on both sides.  So an element of the completion that
carries it to a piece of the other part carries the group of the torus onto that of a torus, and it
matches the vertices on both sides.  A torus with the same fibre class on both sides has no such
piece.  It belongs to a vertex at the boundary, where the matching is known, and the group of the
fibre class decides what is on the other side.

## Main definitions

* `UniversalPairing.EdgeMarks.IsSeparated`: the sides of the tori are known by their groups.
* `UniversalPairing.IsSideMatching`: the matchings of the marks, the pieces and the vertices.

## Main results

* `UniversalPairing.IsSideMatching.exists_matches`: every torus is matched with a torus.
* `UniversalPairing.IsSideMatching.exists_matches_edge`: every edge is matched with an edge.
-/

open Function MulAction

namespace UniversalPairing

section Points

variable {Z X Y : Type} {V V' : Type*} [Group Z] [Group X] [Group Y] [MulAction X V]
  [MulAction Y V'] {i : X →* permLimit Z} {j : Y →* permLimit Z} {N : V → V' → permLimit Z → Prop}

theorem IsOrbitMatching.symm {S : Set V} {S' : Set V'} (h : IsOrbitMatching i j S S' N) :
    IsOrbitMatching j i S' S fun v' v p => N v v' p⁻¹ where
  smul y x hp := by
    have h1 := h.smul x y hp
    rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  mem_left hp := h.mem_right hp
  mem_right hp := h.mem_left hp
  orbit_left hp hq := h.orbit_right hp hq
  orbit_right hp hq := h.orbit_left hp hq
  iff_left {_ _ p q} hp := by
    rw [h.iff_right hp, inv_inv, ← inv_mem_iff (x := p⁻¹ * q), mul_inv_rev, inv_inv]
  iff_right {_ _ p q} hp := by
    rw [h.iff_left hp, inv_inv, ← inv_mem_iff (x := q * p⁻¹), mul_inv_rev, inv_inv]

theorem limitClosure_mono (e : X →* permLimit Z) {K L : Subgroup X} (h : K ≤ L) :
    limitClosure e K ≤ limitClosure e L := fun _ hp k => (hp k).imp fun _ hz => ⟨h hz.1, hz.2⟩

theorem CarriesStabilizer.congr {a b : V} {a' b' : V'} {p : permLimit Z}
    (h : CarriesStabilizer i j a a' p) (hb : stabilizer X b = stabilizer X a)
    (hb' : stabilizer Y b' = stabilizer Y a') : CarriesStabilizer i j b b' p where
  exists_right {x} hx := by
    obtain ⟨y, hy, h1⟩ := h.exists_right (hb.le hx)
    exact ⟨y, hb'.ge hy, h1⟩
  exists_left {y} hy := by
    obtain ⟨x, hx, h1⟩ := h.exists_left (hb'.le hy)
    exact ⟨x, hb.ge hx, h1⟩

end Points

section Tree

variable {Z X : Type} {V W : Type*} [Group Z] [Group X] [MulAction X V] [MulAction X W]

/-- An edge with the mark next to it. -/
def EdgeMarks.IsSide (E : EdgeMarks V W) (d : V × V) : Prop :=
  E.tree.Adj d.1 d.2 ∧ d.1 ∈ E.inner ∪ E.outer

/-- The two sides of a torus have the same group, and no other side has this group.  It is its own
centraliser, and the edges at a vertex are separated in the completion. -/
structure EdgeMarks.IsSeparated (e : X →* permLimit Z) (E : EdgeMarks V W) : Prop where
  injective : Injective e
  smul {d : V × V} (x : X) : E.IsSide d → E.IsSide (x • d)
  smul_ne_swap {d : V × V} (x : X) : E.IsSide d → x • d ≠ d.swap
  exists_opposite {d : V × V} : E.IsSide d → ∃ d', E.IsOpposite d d'
  exists_smul_eq {d d' : V × V} : E.IsOpposite d d' → d.2 = d'.2 → ∃ x : X, x • d = d'
  stabilizer_eq {d d' : V × V} : E.IsOpposite d d' → stabilizer X d' = stabilizer X d
  eq_or_eq {d d' f : V × V} : E.IsOpposite d d' → E.IsSide f →
    stabilizer X f = stabilizer X d → f = d ∨ f = d'
  commute {d : V × V} {x y : X} : E.IsSide d → x • d = d → y • d = d → Commute x y
  smul_eq {d : V × V} {x : X} : E.IsSide d → (∀ y : X, y • d = d → Commute x y) → x • d = d
  eq_of_not_commute {v w : V} {x y : X} : x • v = v → y • v = v → x • w = w → y • w = w →
    ¬ Commute x y → v = w
  separates {v : V} : v ∈ E.inner ∪ E.outer → SeparatesEdges e E.tree v

omit [MulAction X W] in
/-- An element of the closure of the group of a torus that carries the group of another torus onto
this group: then these groups are equal. -/
theorem EdgeMarks.IsSeparated.stabilizer_eq_of_carries {e : X →* permLimit Z} {E : EdgeMarks V W}
    (h : E.IsSeparated e) {d f : V × V} (hd : E.IsSide d) {s : permLimit Z}
    (hs : s ∈ limitClosure e (stabilizer X d)) (hc : CarriesStabilizer e e f d s) :
    stabilizer X f = stabilizer X d := by
  have key : ∀ x y : X, y • d = d → e y = s * e x * s⁻¹ → x = y := fun x y hy hxy => by
    have h1 := commute_of_mem_limitClosure hs fun z hz => (h.commute hd hz hy).map e
    refine h.injective ?_
    rw [eq_mul_inv_iff_mul_eq, ← h1.eq] at hxy
    exact (mul_left_cancel hxy).symm
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hc.exists_right hx
    exact key x y hy hxy ▸ hy
  · obtain ⟨y, hy, hxy⟩ := hc.exists_left hx
    exact key y x hx hxy ▸ hy

namespace EdgeMarks.IsOpposite

variable {E : EdgeMarks V W} {d d' : V × V} (h : E.IsOpposite d d')
include h

theorem symm : E.IsOpposite d' d where
  adj_left := h.adj_right
  adj_right := h.adj_left
  mem_left := h.mem_right
  mem_right := h.mem_left
  ne := h.ne.symm
  swap_or := h.swap_or.imp (fun h1 => by rw [h1, Prod.swap_swap]) fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩

theorem isSide : E.IsSide d :=
  ⟨h.adj_left, h.mem_left⟩

end EdgeMarks.IsOpposite

omit [MulAction X W] in
/-- Equivalent edges with the same group. -/
theorem stabilizer_smul_eq {d f : V × V} (h : stabilizer X f = stabilizer X d) (x : X) :
    stabilizer X (x • f) = stabilizer X (x • d) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, h, ← stabilizer_smul_eq_stabilizer_map_conj]

omit [MulAction X W] in
/-- The squares of elements that keep the group of a torus belong to it. -/
theorem EdgeMarks.IsSeparated.smul_smul_eq {e : X →* permLimit Z} {E : EdgeMarks V W}
    (h : E.IsSeparated e) {d d' : V × V} (hd : E.IsOpposite d d') {x : X}
    (hx : stabilizer X (x • d) = stabilizer X d) : (x * x) • d = d := by
  have hs := hd.isSide
  rw [mul_smul]
  rcases h.eq_or_eq hd (h.smul x hs) hx with h1 | h1
  · rw [h1, h1]
  · refine (h.eq_or_eq hd (h.smul x (h.smul x hs)) ?_).resolve_right fun h2 => ?_
    · rw [stabilizer_smul_eq hx, hx]
    · exact hd.ne (congrArg Prod.fst ((smul_left_cancel x (h2.trans h1.symm)).symm.trans h1))

end Tree

section OneSide

variable {Z X : Type} {V W Λ : Type*} {Q P : Λ → Type*} [Group Z] [Group X] [MulAction X V]
  [MulAction X W] [∀ l, MulAction X (P l)] {i : X →* permLimit Z}
  {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P} {K : Set Λ} {E : EdgeMarks V W}
  {d e f : V × V}

private theorem eq_zero_or_one_or_two (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  decide +revert

namespace IsEdgeMarking

variable (h : IsEdgeMarking A K E) (hT : E.IsSeparated i)
include h hT

/-- A solid piece is next to edges at one vertex only. -/
theorem fst_eq (hd : E.IsSide d) (hf : E.IsSide f) (hc : A.col (E.near d) = 1)
    (hdf : E.near f = E.near d) : f.1 = d.1 := by
  obtain ⟨h1, x, y, hx, hy, hxy⟩ := h.solid hd.1 hd.2 hc
  have h2 := (h.solid hf.1 hf.2 (hdf ▸ hc)).1
  rw [hdf] at h2
  exact hT.eq_of_not_commute (h2 x hx) (h2 y hy) (h1 x hx) (h1 y hy) hxy

/-- Only fibre classes are on both sides of a torus. -/
theorem col_eq_zero (hde : E.IsOpposite d e) (hn : E.near d = E.near e) :
    A.col (E.near d) = 0 := by
  rcases eq_zero_or_one_or_two (A.col (E.near d)) with hc | hc | hc
  · exact hc
  · exact absurd (h.fst_eq hT hde.isSide hde.symm.isSide hc hn.symm).symm hde.ne
  · have h1 := (h.leaf hde hc).2.2
    rw [← hn, hc] at h1
    exact absurd h1 (by decide)

/-- The elements that fix a vertex in `inner` fix the mark next to its edges. -/
theorem smul_near_eq (hd : E.IsSide d) (hdi : d.1 ∈ E.inner) {x : X} (hx : x • d.1 = d.1) :
    x • E.near d = E.near d := by
  have h1 : (x • d).1 = d.1 := hx
  rw [← h.near_smul x hd.1 hd.2, h.near_eq (hT.smul x hd).1 (h1 ▸ hdi), h.near_eq hd.1 hdi, h1]

/-- At the boundary, the group of a mark which is only on one side of the torus fixes this side,
unless it is a solid piece. -/
theorem smul_eq (hde : E.IsOpposite d e) (hd : d.1 ∈ E.outer) (hn : E.near d ≠ E.near e)
    (hc : A.col (E.near d) ≠ 1) {x : X} (hx : x • E.near d = E.near d) : x • d = d := by
  have key : stabilizer X (x • d) = stabilizer X d := by
    rcases eq_zero_or_one_or_two (A.col (E.near d)) with h0 | h0 | h0
    · exact ((h.fibre hde hd h0).resolve_left fun h1 => hn h1.1) x hx
    · exact absurd h0 hc
    · obtain ⟨-, h1, h2⟩ := h.leaf hde h0
      rw [h1] at hx
      exact (h.bare hde (by rw [h0]; decide) (by rw [h2]; decide)).2.2 x hx
  refine (hT.eq_or_eq hde (hT.smul x hde.isSide) key).resolve_right fun h1 => hn ?_
  rw [← h1, h.near_smul x hde.adj_left hde.mem_left, hx]

/-- At the boundary, the group of a mark which is only on one side of the torus fixes the vertex. -/
theorem smul_fst_eq (hde : E.IsOpposite d e) (hd : d.1 ∈ E.outer) (hn : E.near d ≠ E.near e) {x : X}
    (hx : x • E.near d = E.near d) : x • d.1 = d.1 := by
  by_cases hc : A.col (E.near d) = 1
  · exact (h.solid hde.adj_left hde.mem_left hc).1 x hx
  · exact congrArg Prod.fst (h.smul_eq hT hde hd hn hc hx)

end IsEdgeMarking

end OneSide

section Sides

variable {Z X Y : Type} {V V' W W' Λ : Type*} {Q P P' : Λ → Type*} [Group Z] [Group X] [Group Y]
  [MulAction X V] [MulAction Y V'] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)]

/-- Marks next to the edges of two trees, and pieces at their tori, in a common completion. -/
structure IsSideMatching (i : X →* permLimit Z) (j : Y →* permLimit Z)
    (A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P)
    (B : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) Y W' P') (K : Set Λ) (E : EdgeMarks V W)
    (E' : EdgeMarks V' W') (C : W → W' → permLimit Z → Prop)
    (D : ∀ l, P l → P' l → permLimit Z → Prop) (N : V → V' → permLimit Z → Prop) : Prop where
  tree_left : E.IsSeparated i
  tree_right : E'.IsSeparated j
  marks_left : IsEdgeMarking A K E
  marks_right : IsEdgeMarking B K E'
  injOn_left : Set.InjOn E.mark E.inner
  injOn_right : Set.InjOn E'.mark E'.inner
  large_left {v} : v ∈ E.inner → ∃ x y : X, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y)
  large_right {v} : v ∈ E'.inner → ∃ x y : Y, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y)
  points : IsOrbitMatching i j Set.univ Set.univ C
  vertices : IsOrbitMatching i j (E.inner ∪ E.outer) (E'.inner ∪ E'.outer) N
  col_eq {w w' p} : C w w' p → A.col w = B.col w'
  exists_left {l} (w' : P' l) : ∃ w p, D l w w' p
  exists_right {l} (w : P l) : ∃ w' p, D l w w' p
  op {l w w' p} (o : Bool) : D l w w' p → C (A.op l o w) (B.op l o w') p
  val {l w w' p} (q : Q l) : D l w w' p → j (B.val l q w') = p * i (A.val l q w) * p⁻¹
  inner {v v' p} : v ∈ E.inner → v' ∈ E'.inner → C (E.mark v) (E'.mark v') p → N v v' p
  mem_outer {v v' p} : N v v' p → (v ∈ E.outer ↔ v' ∈ E'.outer)
  outer_left {d} : E.tree.Adj d.1 d.2 → d.1 ∈ E.outer → ∃ d' p, E'.IsSide d' ∧ N d.1 d'.1 p ∧
    C (E.near d) (E'.near d') p ∧ CarriesStabilizer i j d d' p
  outer_right {d'} : E'.tree.Adj d'.1 d'.2 → d'.1 ∈ E'.outer → ∃ d p, E.IsSide d ∧ N d.1 d'.1 p ∧
    C (E.near d) (E'.near d') p ∧ CarriesStabilizer i j d d' p

namespace IsSideMatching

variable {i : X →* permLimit Z} {j : Y →* permLimit Z}
  {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P}
  {B : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) Y W' P'} {K : Set Λ} {E : EdgeMarks V W}
  {E' : EdgeMarks V' W'} {C : W → W' → permLimit Z → Prop}
  {D : ∀ l, P l → P' l → permLimit Z → Prop} {N : V → V' → permLimit Z → Prop}
  (h : IsSideMatching i j A B K E E' C D N)
include h

/-- The two manifolds may be exchanged. -/
theorem symm : IsSideMatching j i B A K E' E (fun w' w p => C w w' p⁻¹)
    (fun l w' w p => D l w w' p⁻¹) fun v' v p => N v v' p⁻¹ where
  tree_left := h.tree_right
  tree_right := h.tree_left
  marks_left := h.marks_right
  marks_right := h.marks_left
  injOn_left := h.injOn_right
  injOn_right := h.injOn_left
  large_left := h.large_right
  large_right := h.large_left
  points := h.points.symm
  vertices := h.vertices.symm
  col_eq hp := (h.col_eq hp).symm
  exists_left w := by
    obtain ⟨w', p, hp⟩ := h.exists_right w
    exact ⟨w', p⁻¹, by rwa [inv_inv]⟩
  exists_right w' := by
    obtain ⟨w, p, hp⟩ := h.exists_left w'
    exact ⟨w, p⁻¹, by rwa [inv_inv]⟩
  op o hp := h.op o hp
  val q hp := by
    rw [h.val q hp]
    group
  inner h1 h2 hp := h.inner h2 h1 hp
  mem_outer hp := (h.mem_outer hp).symm
  outer_left h1 h2 := by
    obtain ⟨d, p, h3, h4, h5, h6⟩ := h.outer_right h1 h2
    exact ⟨d, p⁻¹, h3, by rwa [inv_inv], by rwa [inv_inv], h6.symm⟩
  outer_right h1 h2 := by
    obtain ⟨d', p, h3, h4, h5, h6⟩ := h.outer_left h1 h2
    exact ⟨d', p⁻¹, h3, by rwa [inv_inv], by rwa [inv_inv], h6.symm⟩

/-- One element does not match both sides of a torus with one vertex. -/
theorem false_of_matches {d e : V × V} {v' : V'} {p : permLimit Z} (hde : E.IsOpposite d e)
    (h1 : N d.1 v' p) (h2 : N e.1 v' p) : False := by
  obtain ⟨x, hx⟩ := h.vertices.orbit_left h1 h2
  have h3 := h.vertices.smul x 1 h1
  rw [hx, one_smul, map_one, one_mul] at h3
  have h4 := (h.vertices.iff_left h2).1 h3
  rw [inv_mul_cancel_left] at h4
  have hxd : x • d = (e.1, x • d.2) := Prod.ext hx rfl
  have h5 := (CarriesStabilizer.of_smul i x d).symm.congr rfl (h.tree_left.stabilizer_eq hde)
  have h6 : E.tree.Adj e.1 (x • d.2) := by
    have := (h.tree_left.smul x hde.isSide).1
    rwa [hxd] at this
  rw [hxd] at h5
  obtain ⟨z, hz, hzx⟩ := h.tree_left.separates hde.mem_right (x • d.2) e.2 h6 hde.adj_right _ h4 h5
  have h7 : (z * x) • d = d := h.tree_left.smul_eq hde.isSide fun y hy => by
    have h8 := hzx (x * y * x⁻¹) (by rw [← hxd, mul_smul, inv_smul_smul, mul_smul, hy])
    have h9 : i y = i (z * x * y * (z * x)⁻¹) := by
      rw [show z * x * y * (z * x)⁻¹ = z * (x * y * x⁻¹) * z⁻¹ by group, ← h8]
      simp only [map_mul, map_inv]
      group
    have h10 := h.tree_left.injective h9
    exact (eq_mul_inv_iff_mul_eq.1 h10).symm
  rw [mul_smul, hxd, hz] at h7
  exact hde.ne (congrArg Prod.fst h7).symm

/-- An element of the closure of a group that keeps a torus is one of its elements, up to the
closure of the group of the torus. -/
theorem exists_mem_limitClosure {d' e' : V' × V'} (hde' : E'.IsOpposite d' e') {H : Subgroup Y}
    (hH : ∀ y ∈ H, stabilizer Y (y • d') = stabilizer Y d') {s : permLimit Z}
    (hs : s ∈ limitClosure j H) : ∃ y ∈ H, (j y)⁻¹ * s ∈ limitClosure j (stabilizer Y d') := by
  have key : ∀ y ∈ H, y • d' = d' ∨ y • d' = e' := fun y hy =>
    h.tree_right.eq_or_eq hde' (h.tree_right.smul y hde'.isSide) (hH y hy)
  by_cases hk : ∃ y ∈ H, y • d' = e'
  · obtain ⟨k, hk, hke⟩ := hk
    rcases mem_limitClosure_or (L := stabilizer Y d') (k := k) (fun z hz =>
      (key z hz).imp_right fun hze => by
        rw [mem_stabilizer_iff, mul_smul, hze, ← hke, inv_smul_smul]) hs with h1 | h1
    · exact ⟨1, one_mem H, by rwa [map_one, inv_one, one_mul]⟩
    · exact ⟨k, hk, h1⟩
  · exact ⟨1, one_mem H, by
      rw [map_one, inv_one, one_mul]
      exact limitClosure_mono j (fun y hy => (key y hy).resolve_right fun h1 => hk ⟨y, hy, h1⟩) hs⟩

/-- **From one side of a torus to the other.**  The element `p` matches the one side, and `r` the
other side; they differ by the closure of a group that keeps the torus.  Then `p` matches the other
side, too. -/
theorem matches_of_keeps {d e : V × V} {d' e' f' : V' × V'} {p r : permLimit Z}
    (hde : E.IsOpposite d e) (hde' : E'.IsOpposite d' e') (hp : N d.1 d'.1 p)
    (hpc : CarriesStabilizer i j d d' p) (hf' : E'.IsSide f') (hr : N e.1 f'.1 r)
    (hrc : CarriesStabilizer i j e f' r) {H : Subgroup Y}
    (hH : ∀ y ∈ H, stabilizer Y (y • d') = stabilizer Y d')
    (hs : p * r⁻¹ ∈ limitClosure j H) : N e.1 e'.1 p := by
  obtain ⟨z, hz, hzs⟩ := h.exists_mem_limitClosure hde' hH hs
  -- the side `z • f'` has the group of the torus of `d'`
  have h1 := (CarriesStabilizer.of_smul j z d').conj_mem_limitClosure hzs
  rw [mul_inv_cancel_left] at h1
  have h2 : p * r⁻¹ * (j z)⁻¹ ∈ limitClosure j (stabilizer Y d') := by rwa [← hH z hz]
  have h3 : CarriesStabilizer j j (z • f') d' (p * r⁻¹ * (j z)⁻¹) := by
    have h4 := ((CarriesStabilizer.of_smul j z f').symm.trans hrc.symm).trans
      (hpc.congr (h.tree_left.stabilizer_eq hde) rfl)
    rwa [← mul_assoc] at h4
  have h4 := h.tree_right.stabilizer_eq_of_carries hde'.isSide h2 h3
  have h5 := h.vertices.smul 1 z hr
  rw [one_smul, map_one, inv_one, mul_one] at h5
  have h6 : N e.1 (z • f').1 p := (h.vertices.iff_right h5).2 <| by
    rw [mul_inv_rev, ← mul_assoc]
    exact limitClosure_mono j (fun y hy => congrArg Prod.fst (h4.ge hy)) h2
  rcases h.tree_right.eq_or_eq hde' (h.tree_right.smul z hf') h4 with h7 | h7
  · rw [h7] at h6
    exact (h.false_of_matches hde hp h6).elim
  · rwa [h7] at h6

/-- A side at the boundary is matched with one that has a given mark. -/
theorem exists_outer {d : V × V} {w' : W'} {p : permLimit Z} (hd : E.tree.Adj d.1 d.2)
    (hdo : d.1 ∈ E.outer) (hp : C (E.near d) w' p) : ∃ f' r, E'.IsSide f' ∧ E'.near f' = w' ∧
      N d.1 f'.1 r ∧ C (E.near d) w' r ∧ CarriesStabilizer i j d f' r := by
  obtain ⟨d', q, h1, h2, h3, h4⟩ := h.outer_left hd hdo
  obtain ⟨y, hy⟩ := h.points.orbit_right h3 hp
  have h5 := h.vertices.smul 1 y h2
  have h6 := h.points.smul 1 y h3
  rw [one_smul, map_one, inv_one, mul_one] at h5 h6
  exact ⟨y • d', j y * q, h.tree_right.smul y h1, by rw [h.marks_right.near_smul y h1.1 h1.2, hy],
    h5, by rwa [hy] at h6, h4.trans (.of_smul j y d')⟩

/-- Elements that carry a mark to one mark and the group of a torus onto that of a torus differ by
the closure of the group of the torus, if this group contains that of the mark. -/
theorem stabilizer_eq_of_forall {d : V × V} {d' f' : V' × V'} {w : W} {w' : W'} {p q : permLimit Z}
    (hd : E.IsSide d) (hw : ∀ x : X, x • w = w → x • d = d) (hp : C w w' p) (hq : C w w' q)
    (hpc : CarriesStabilizer i j d d' p) (hqc : CarriesStabilizer i j d f' q) :
    stabilizer Y f' = stabilizer Y d' := by
  have h1 := limitClosure_mono i (K := stabilizer X w) (L := stabilizer X d) hw
    ((h.points.iff_left hp).1 hq)
  have key : ∀ x : X, x • d = d → q * i x * q⁻¹ = p * i x * p⁻¹ := fun x hx => by
    have h2 := (commute_of_mem_limitClosure h1 fun z hz => (h.tree_left.commute hd hz hx).map i).eq
    rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, inv_inv] at h2
    rw [h2]
    group
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, h2⟩ := hqc.exists_left hy
    obtain ⟨z, hz, h3⟩ := hpc.exists_right hx
    rw [key x hx, ← h3] at h2
    exact h.tree_right.injective h2 ▸ hz
  · obtain ⟨x, hx, h2⟩ := hpc.exists_left hy
    obtain ⟨z, hz, h3⟩ := hqc.exists_right hx
    rw [← key x hx, ← h3] at h2
    exact h.tree_right.injective h2 ▸ hz

/-- **From marks to vertices**, at the boundary. -/
theorem matches_of_outer {d e : V × V} {d' e' : V' × V'} {p : permLimit Z}
    (hde : E.IsOpposite d e) (hde' : E'.IsOpposite d' e') (hn : E.near d ≠ E.near e)
    (hn' : E'.near d' ≠ E'.near e') (hp : C (E.near d) (E'.near d') p)
    (hpc : CarriesStabilizer i j d d' p) (hd : d.1 ∈ E.outer) : N d.1 d'.1 p := by
  obtain ⟨f', r, h1, h2, h3, h4, h5⟩ := h.exists_outer hde.adj_left hd hp
  have h6 : N d.1 f'.1 p := (h.vertices.iff_left h3).2 <| limitClosure_mono i
    (fun x hx => h.marks_left.smul_fst_eq h.tree_left hde hd hn hx) ((h.points.iff_left h4).1 hp)
  suffices f'.1 = d'.1 by rwa [← this]
  by_cases hc : A.col (E.near d) = 1
  · exact h.marks_right.fst_eq h.tree_right hde'.isSide h1 ((h.col_eq hp).symm.trans hc) h2
  · rcases h.tree_right.eq_or_eq hde' h1 (h.stabilizer_eq_of_forall hde.isSide
      (fun x hx => h.marks_left.smul_eq h.tree_left hde hd hn hc hx) hp h4 hpc h5) with h7 | h7
    · rw [h7]
    · exact absurd (h7 ▸ h2).symm hn'

/-- **From marks to vertices.**  An element that carries the mark on one side of a torus to that on
one side of another torus, and the group of the torus onto that of the other torus, matches the
vertices. -/
theorem matches_of_near {d e : V × V} {d' e' : V' × V'} {p : permLimit Z}
    (hde : E.IsOpposite d e) (hde' : E'.IsOpposite d' e') (hn : E.near d ≠ E.near e)
    (hn' : E'.near d' ≠ E'.near e') (hp : C (E.near d) (E'.near d') p)
    (hpc : CarriesStabilizer i j d d' p) : N d.1 d'.1 p := by
  rcases hde.mem_left with hd | hd
  · rcases hde'.mem_left with hd' | hd'
    · rw [h.marks_left.near_eq hde.adj_left hd, h.marks_right.near_eq hde'.adj_left hd'] at hp
      exact h.inner hd hd' hp
    · have h1 := h.symm.matches_of_outer hde' hde hn' hn (p := p⁻¹) (by rwa [inv_inv]) hpc.symm hd'
      rwa [inv_inv] at h1
  · exact h.matches_of_outer hde hde' hn hn' hp hpc hd

/-- A piece at a torus corresponds to a piece at a torus. -/
theorem exists_of_piece {d : V × V} {l : Λ} (hl : l ∈ K) (w : P l)
    (hw : Set.range (fun q => A.val l q w) = stabilizer X d) : ∃ d' e' p, E'.IsOpposite d' e' ∧
      E'.near d' ≠ E'.near e' ∧ (B.col (E'.near d') = 0 → B.col (E'.near e') = 0) ∧
        CarriesStabilizer i j d d' p ∧ C (A.op l false w) (E'.near d') p ∧
          C (A.op l true w) (E'.far B.col d' e') p := by
  obtain ⟨w', p, hp⟩ := h.exists_right w
  obtain ⟨d', e', h1, h2, h3, h4, h5, h6⟩ := h.marks_right.exists_edge hl w'
  refine ⟨d', e', p, h1, h2, h3, ⟨fun {x} hx => ?_, fun {y} hy => ?_⟩, h5 ▸ h.op false hp,
    h6 ▸ h.op true hp⟩
  · obtain ⟨q, rfl⟩ := hw.ge hx
    exact ⟨_, h4.le ⟨q, rfl⟩, h.val q hp⟩
  · obtain ⟨q, rfl⟩ := h4.ge hy
    exact ⟨_, hw.le ⟨q, rfl⟩, h.val q hp⟩

/-- What a fibre class corresponds to is no torus. -/
theorem far_eq {d' e' : V' × V'} (hde' : E'.IsOpposite d' e')
    (hc : B.col (E'.near d') = 0 → B.col (E'.near e') = 0)
    (h0 : B.col (E'.far B.col d' e') = 0) : E'.far B.col d' e' = E'.near e' := by
  by_cases h1 : B.col (E'.near e') = 0
  · exact if_pos h1
  · have h2 := (h.marks_right.bare hde' (fun h3 => h1 (hc h3)) h1).2.1
    rw [EdgeMarks.far, if_neg h1, h2] at h0
    exact absurd h0 (by decide)

/-- **Tori next to a fibre class on one side only.** -/
theorem exists_of_fibre {d e : V × V} (hde : E.IsOpposite d e) (hn : E.near d ≠ E.near e)
    (he : A.col (E.near e) = 0) : ∃ d' e' p, E'.IsOpposite d' e' ∧ E'.near d' ≠ E'.near e' ∧
      CarriesStabilizer i j d d' p ∧ C (E.near d) (E'.near d') p ∧ C (E.near e) (E'.near e') p := by
  rcases eq_zero_or_one_or_two (A.col (E.near d)) with hd | hd | hd
  · obtain ⟨l, hl, w, hw, h1⟩ := h.marks_left.exists_torus hde hd he hn
    obtain ⟨d', e', p, h2, h3, h4, h5, h6, h7⟩ := h.exists_of_piece hl w hw
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · rw [h1] at h6
      rw [h1'] at h7
      rw [h.far_eq h2 h4 ((h.col_eq h7).symm.trans he)] at h7
      exact ⟨d', e', p, h2, h3, h5, h6, h7⟩
    · rw [h1] at h6
      rw [h1'] at h7
      rw [h.far_eq h2 h4 ((h.col_eq h7).symm.trans hd)] at h7
      exact ⟨e', d', p, h2.symm, h3.symm, h5.congr rfl (h.tree_right.stabilizer_eq h2), h7, h6⟩
  · obtain ⟨l, hl, w, hw, h1, h1'⟩ := h.marks_left.exists_dart hde hd
    obtain ⟨d', e', p, h2, h3, h4, h5, h6, h7⟩ := h.exists_of_piece hl w hw
    rw [h1] at h6
    rw [h1', EdgeMarks.far, if_pos he] at h7
    rw [h.far_eq h2 h4 ((h.col_eq h7).symm.trans he)] at h7
    exact ⟨d', e', p, h2, h3, h5, h6, h7⟩
  · have h1 := (h.marks_left.leaf hde hd).2.2
    rw [he] at h1
    exact absurd h1 (by decide)

/-- **Tori that no fibre class meets**, next to a solid piece. -/
theorem exists_of_solid {d e : V × V} (hde : E.IsOpposite d e) (hd : A.col (E.near d) = 1)
    (he : A.col (E.near e) ≠ 0) : ∃ d' e' p, E'.IsOpposite d' e' ∧ E'.near d' ≠ E'.near e' ∧
      B.col (E'.near d') ≠ 0 ∧ B.col (E'.near e') ≠ 0 ∧ CarriesStabilizer i j d d' p ∧
        C (E.near d) (E'.near d') p ∧ C (E.torus d) (E'.torus d') p := by
  obtain ⟨l, hl, w, hw, h1, h1'⟩ := h.marks_left.exists_dart hde hd
  obtain ⟨d', e', p, h2, h3, h4, h5, h6, h7⟩ := h.exists_of_piece hl w hw
  rw [h1] at h6
  rw [h1', EdgeMarks.far, if_neg he] at h7
  have h8 : B.col (E'.near d') ≠ 0 := by
    rw [← h.col_eq h6, hd]
    decide
  have h9 : B.col (E'.near e') ≠ 0 := fun h0 => by
    have h10 := h.col_eq h7
    rw [(h.marks_left.bare hde (by rw [hd]; decide) he).2.1, EdgeMarks.far, if_pos h0, h0] at h10
    exact absurd h10 (by decide)
  rw [EdgeMarks.far, if_neg h9] at h7
  exact ⟨d', e', p, h2, h3, h8, h9, h5, h6, h7⟩

/-- The groups of corresponding marks are similar: if the squares of the elements of one of them
belong to the group of a torus, then squares in the other one commute. -/
theorem commute_of_smul_eq {w : W} {w' : W'} {q : permLimit Z} (hq : C w w' q) {d' : V' × V'}
    (hd' : E'.IsSide d') (hsq : ∀ y : Y, y • w' = w' → (y * y) • d' = d') {x z : X} (hx : x • w = w)
    (hz : z • w = w) : Commute (x * x) (z * z) := by
  have key : ∀ {x : X}, x • w = w →
      q * i (x * x) * q⁻¹ ∈ limitClosure j (stabilizer Y d') := fun {x} hx k => by
    have h1 : C w w' (q * i x) := (h.points.iff_left hq).2 (by
      rw [inv_mul_cancel_left]
      exact mem_limitClosure_of_mem i hx)
    obtain ⟨y, hy, h2⟩ := (h.points.iff_right hq).1 h1 k
    refine ⟨y * y, hsq y hy, ?_⟩
    rw [map_mul, map_mul, h2, ← map_mul, map_mul i]
    congr 1
    group
  have h1 := commute_of_mem_limitClosure (key hx) fun y hy => (commute_of_mem_limitClosure (key hz)
    fun y' hy' => (h.tree_right.commute hd' hy' hy).map j).symm
  exact .of_map h.tree_left.injective ((Commute.conj_iff q).1 h1)

/-- At the boundary, a fibre class on both sides of a torus corresponds to such a class. -/
theorem near_eq_near {d e : V × V} {d' e' : V' × V'} {q : permLimit Z} (hde : E.IsOpposite d e)
    (hde' : E'.IsOpposite d' e') (hd' : d'.1 ∈ E'.outer) (hq : C (E.near d) (E'.near d') q)
    (hqc : CarriesStabilizer i j d d' q) (hn : E.near d = E.near e) : E'.near d' = E'.near e' := by
  by_contra hn'
  have hc : B.col (E'.near d') = 0 :=
    (h.col_eq hq).symm.trans (h.marks_left.col_eq_zero h.tree_left hde hn)
  obtain ⟨f, g, p, h1, h2, h3, -, h5⟩ := h.symm.exists_of_fibre hde'.symm (Ne.symm hn') hc
  have hq' : C (E.near d) (E'.near d') (q⁻¹)⁻¹ := by rwa [inv_inv]
  obtain ⟨x, hx⟩ := h.points.orbit_left h5 hq'
  have h6 := h.points.smul x 1 h5
  rw [one_smul, map_one, one_mul, hx] at h6
  have h7 : CarriesStabilizer j i d' (x • g) (i x * p) :=
    (h3.congr (h.tree_right.stabilizer_eq hde').symm (h.tree_left.stabilizer_eq h1)).trans
      (.of_smul i x g)
  have h8 := h.symm.stabilizer_eq_of_forall hde'.isSide (fun y hy =>
    h.marks_right.smul_eq h.tree_right hde' hd' hn' (by rw [hc]; decide) hy) hq'
      (q := i x * p) (by rwa [mul_inv_rev]) hqc.symm h7
  have h9 : ∀ {u : V × V}, E.IsSide u → stabilizer X u = stabilizer X d →
      E.near u = E.near d := fun hu hs => by
    rcases h.tree_left.eq_or_eq hde hu hs with rfl | rfl
    exacts [rfl, hn.symm]
  have h10 := h9 (h.tree_left.smul x h1.isSide) ((stabilizer_smul_eq
    (h.tree_left.stabilizer_eq h1) x).symm.trans h8)
  have h11 := h9 (h.tree_left.smul x h1.symm.isSide) h8
  rw [h.marks_left.near_smul x h1.adj_left h1.mem_left] at h10
  rw [h.marks_left.near_smul x h1.adj_right h1.mem_right] at h11
  exact h2 (smul_left_cancel x (h10.trans h11.symm))

/-- A vertex in `inner` has a large group: it does not keep a torus. -/
theorem not_forall_stabilizer_eq {d e : V × V} {d' e' : V' × V'} {q : permLimit Z}
    (hde : E.IsOpposite d e) (hde' : E'.IsOpposite d' e') (hq : C (E.near d) (E'.near d') q)
    (hn : E.near d = E.near e) (he : e.1 ∈ E.inner) : ¬ ∀ y : Y, y • E'.near d' = E'.near d' →
      stabilizer Y (y • d') = stabilizer Y d' := fun hy => by
  obtain ⟨x, z, hx, hz, hxz⟩ := h.large_left he
  rw [hn] at hq
  exact hxz (h.commute_of_smul_eq hq hde'.isSide
    (fun y hy' => h.tree_right.smul_smul_eq hde' (hy y hy'))
    (h.marks_left.smul_near_eq h.tree_left hde.symm.isSide he hx)
    (h.marks_left.smul_near_eq h.tree_left hde.symm.isSide he hz))

/-- **Tori with the same fibre class on both sides**, at the boundary. -/
theorem exists_matches_of_near_eq {d e : V × V} (hde : E.IsOpposite d e) (hd : d.1 ∈ E.outer)
    (hn : E.near d = E.near e) : ∃ d' e' p, E'.IsOpposite d' e' ∧ N d.1 d'.1 p ∧ N e.1 e'.1 p ∧
      CarriesStabilizer i j d d' p := by
  obtain ⟨d', q, h1, h2, h3, h4⟩ := h.outer_left hde.adj_left hd
  obtain ⟨e', hde'⟩ := h.tree_right.exists_opposite h1
  have hd' := (h.mem_outer h2).1 hd
  have hn' := h.near_eq_near hde hde' hd' h3 h4 hn
  have hc := h.marks_left.col_eq_zero h.tree_left hde hn
  have hc' := h.marks_right.col_eq_zero h.tree_right hde' hn'
  refine ⟨d', e', q, hde', h2, ?_, h4⟩
  rcases h.marks_right.fibre hde' hd' hc' with ⟨-, he'⟩ | hy
  · have he := ((h.marks_left.fibre hde hd hc).resolve_right (h.symm.not_forall_stabilizer_eq hde'
      hde (q := q⁻¹) (by rwa [inv_inv]) hn' he')).2
    rw [hn, hn', h.marks_left.near_eq hde.adj_right he, h.marks_right.near_eq hde'.adj_right he']
      at h3
    exact h.inner he he' h3
  · have he := hde.mem_right.resolve_left fun he =>
      h.not_forall_stabilizer_eq hde hde' h3 hn he hy
    obtain ⟨f', r, h5, -, h6, h7, h8⟩ := h.exists_outer hde.adj_right he (hn ▸ h3)
    rw [← hn] at h7
    exact h.matches_of_keeps hde hde' h2 h4 h5 h6 h8 (H := stabilizer Y (E'.near d')) hy
      ((h.points.iff_right h7).1 h3)

/-- One side of a torus that no fibre class meets. -/
theorem exists_torus {d e : V × V} (hde : E.IsOpposite d e) (hd : A.col (E.near d) ≠ 0)
    (he : A.col (E.near e) ≠ 0) : ∃ d' e' p, E'.IsOpposite d' e' ∧ B.col (E'.near d') ≠ 0 ∧
      B.col (E'.near e') ≠ 0 ∧ N d.1 d'.1 p ∧ C (E.torus d) (E'.torus d') p ∧
        CarriesStabilizer i j d d' p := by
  rcases eq_zero_or_one_or_two (A.col (E.near d)) with h0 | h0 | h0
  · exact absurd h0 hd
  · obtain ⟨d', e', p, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_of_solid hde h0 he
    exact ⟨d', e', p, h1, h3, h4, h.matches_of_near hde h1 (fun hn =>
      hd (h.marks_left.col_eq_zero h.tree_left hde hn)) h2 h6 h5, h7, h5⟩
  · obtain ⟨h1, h2, -⟩ := h.marks_left.leaf hde h0
    obtain ⟨d', p, h3, h4, h5, h6⟩ := h.outer_left hde.adj_left h1
    obtain ⟨e', hde'⟩ := h.tree_right.exists_opposite h3
    have h7 := (h.col_eq h5).symm.trans h0
    obtain ⟨-, h8, h9⟩ := h.marks_right.leaf hde' h7
    rw [h2, h8] at h5
    exact ⟨d', e', p, hde', by rw [h7]; decide, by rw [h9]; decide, h4, h5, h6⟩

/-- **Every torus is matched**: one element of the completion matches the vertices on both sides and
carries the group of the torus onto that of a torus. -/
theorem exists_matches {d e : V × V} (hde : E.IsOpposite d e) : ∃ d' e' p, E'.IsOpposite d' e' ∧
    N d.1 d'.1 p ∧ N e.1 e'.1 p ∧ CarriesStabilizer i j d d' p := by
  have hswap : (∃ d' e' p, E'.IsOpposite d' e' ∧ N e.1 d'.1 p ∧ N d.1 e'.1 p ∧
      CarriesStabilizer i j e d' p) → ∃ d' e' p, E'.IsOpposite d' e' ∧ N d.1 d'.1 p ∧
        N e.1 e'.1 p ∧ CarriesStabilizer i j d d' p := fun ⟨d', e', p, h1, h2, h3, h4⟩ =>
    ⟨e', d', p, h1.symm, h3, h2, h4.congr (h.tree_left.stabilizer_eq hde).symm
      (h.tree_right.stabilizer_eq h1)⟩
  have hfibre : ∀ {d e}, E.IsOpposite d e → E.near d ≠ E.near e → A.col (E.near e) = 0 →
      ∃ d' e' p, E'.IsOpposite d' e' ∧ N d.1 d'.1 p ∧ N e.1 e'.1 p ∧
        CarriesStabilizer i j d d' p := fun {d e} hde hn he => by
    obtain ⟨d', e', p, h1, h2, h3, h4, h5⟩ := h.exists_of_fibre hde hn he
    exact ⟨d', e', p, h1, h.matches_of_near hde h1 hn h2 h4 h3, h.matches_of_near hde.symm h1.symm
      hn.symm h2.symm h5 (h3.congr (h.tree_left.stabilizer_eq hde) (h.tree_right.stabilizer_eq h1)),
      h3⟩
  by_cases hn : E.near d = E.near e
  · rcases hde.mem_left with hd | hd
    · rcases hde.mem_right with he | he
      · rw [h.marks_left.near_eq hde.adj_left hd, h.marks_left.near_eq hde.adj_right he] at hn
        exact absurd (h.injOn_left hd he hn) hde.ne
      · exact hswap (h.exists_matches_of_near_eq hde.symm he hn.symm)
    · exact h.exists_matches_of_near_eq hde hd hn
  by_cases he : A.col (E.near e) = 0
  · exact hfibre hde hn he
  by_cases hd : A.col (E.near d) = 0
  · exact hswap (hfibre hde.symm (Ne.symm hn) hd)
  -- no fibre class meets the torus, which is a mark
  obtain ⟨d', e', p, h1, h2, h3, h4, h5, h6⟩ := h.exists_torus hde hd he
  obtain ⟨f', g', r, h7, -, -, h8, h9, h10⟩ := h.exists_torus hde.symm he hd
  rw [← (h.marks_left.bare hde hd he).1] at h9
  obtain ⟨y, hy⟩ := h.points.orbit_right h9 h5
  have h11 := h.vertices.smul 1 y h8
  have h12 := h.points.smul 1 y h9
  rw [one_smul, map_one, inv_one, mul_one] at h11 h12
  rw [hy] at h12
  exact ⟨d', e', p, h1, h4, h.matches_of_keeps hde h1 h4 h6 (h.tree_right.smul y h7.isSide) h11
    (H := stabilizer Y (E'.torus d')) (h10.trans (.of_smul j y f'))
      (h.marks_right.bare h1 h2 h3).2.2 ((h.points.iff_right h12).1 h5), h6⟩

/-- **Exchanges of the sides.**  If the two sides of a torus are exchanged, so are those of a torus
that is matched with it. -/
theorem exists_smul_eq {d e : V × V} {d' e' : V' × V'} {p : permLimit Z} (hde : E.IsOpposite d e)
    (hde' : E'.IsOpposite d' e') (h1 : N d.1 d'.1 p) (h2 : N e.1 e'.1 p)
    (h3 : CarriesStabilizer i j d d' p) {k : Y} (hk : k • d' = e') : ∃ x : X, x • d = e := by
  have h4 := h.vertices.smul 1 k⁻¹ h2
  rw [← hk, show k⁻¹ • (k • d').1 = d'.1 from inv_smul_smul k d'.1, one_smul, map_one, inv_one,
    mul_one] at h4
  obtain ⟨x, hx⟩ := h.vertices.orbit_left h1 h4
  have h5 := h.vertices.smul x 1 h1
  rw [hx, one_smul, map_one, one_mul] at h5
  have h6 := (h.vertices.iff_left h4).1 h5
  have hxd : x • d = (e.1, x • d.2) := Prod.ext hx rfl
  have h7 := (((CarriesStabilizer.of_smul i x d).symm.trans h3).trans (.of_smul j k d')).trans
    (h3.congr (h.tree_left.stabilizer_eq hde)
      (hk ▸ h.tree_right.stabilizer_eq hde' : stabilizer Y (k • d') = stabilizer Y d')).symm
  rw [hxd] at h7
  have h8 : E.tree.Adj e.1 (x • d.2) := by
    have := (h.tree_left.smul x hde.isSide).1
    rwa [hxd] at this
  obtain ⟨z, hz, -⟩ := h.tree_left.separates hde.mem_right (x • d.2) e.2 h8 hde.adj_right _ h6 (by
    rwa [mul_inv_rev, map_inv, inv_inv, mul_assoc])
  exact ⟨z * x, by rw [mul_smul, hxd, hz]⟩

/-- **Every edge is matched with an edge**, at an end with a condition. -/
theorem exists_matches_of_isSide {d : V × V} (hd : E.IsSide d) : ∃ d' p, E'.IsSide d' ∧
    N d.1 d'.1 p ∧ CarriesStabilizer i j d d' p ∧ (N d.2 d'.2 p ∨ d.2 ∉ E.inner ∪ E.outer ∧
      d'.2 ∉ E'.inner ∪ E'.outer ∧ ∃ c c', E.tree.Adj d.2 c ∧ c ≠ d.1 ∧ E'.tree.Adj d'.2 c' ∧
        c' ≠ d'.1 ∧ N c c' p) := by
  obtain ⟨e, hde⟩ := h.tree_left.exists_opposite hd
  obtain ⟨d', e', p, hde', h1, h2, h3⟩ := h.exists_matches hde
  refine ⟨d', p, hde'.isSide, h1, h3, ?_⟩
  rcases hde.swap_or with h4 | ⟨h4, h5⟩
  · rcases hde'.swap_or with h6 | ⟨h6, -⟩
    · rw [h4, h6] at h2
      exact .inl h2
    · obtain ⟨k, hk⟩ := h.tree_right.exists_smul_eq hde' h6
      obtain ⟨x, hx⟩ := h.exists_smul_eq hde hde' h1 h2 h3 hk
      exact absurd (hx.trans h4) (h.tree_left.smul_ne_swap x hd)
  · rcases hde'.swap_or with h6 | ⟨h6, h7⟩
    · obtain ⟨k, hk⟩ := h.tree_left.exists_smul_eq hde h4
      obtain ⟨y, hy⟩ := h.symm.exists_smul_eq hde' hde (p := p⁻¹) (by rwa [inv_inv])
        (by rwa [inv_inv]) h3.symm hk
      exact absurd (hy.trans h6) (h.tree_right.smul_ne_swap y hde'.isSide)
    · exact .inr ⟨h5, h7, e.1, e'.1, h4 ▸ hde.adj_right.symm, hde.ne.symm,
        h6 ▸ hde'.adj_right.symm, hde'.ne.symm, h2⟩

/-- **Every edge is matched with an edge.**  One element matches both ends and carries the group of
the edge onto that of an edge.  If there is no condition at the first end, then this element matches
another neighbour of this end, too. -/
theorem exists_matches_edge
    (hmem : ∀ a b, E.tree.Adj a b → a ∈ E.inner ∪ E.outer ∨ b ∈ E.inner ∪ E.outer) {d : V × V}
    (hd : E.tree.Adj d.1 d.2) : ∃ (d' : V' × V') (p : permLimit Z), E'.tree.Adj d'.1 d'.2 ∧
      (N d.1 d'.1 p ∨ d.1 ∉ E.inner ∪ E.outer ∧ d'.1 ∉ E'.inner ∪ E'.outer) ∧
        (N d.2 d'.2 p ∨ d.2 ∉ E.inner ∪ E.outer ∧ d'.2 ∉ E'.inner ∪ E'.outer) ∧
          CarriesStabilizer i j d d' p ∧ (d.1 ∉ E.inner ∪ E.outer → ∃ c c', E.tree.Adj d.1 c ∧
            c ≠ d.2 ∧ E'.tree.Adj d'.1 c' ∧ c' ≠ d'.2 ∧ N c c' p) := by
  by_cases h1 : d.1 ∈ E.inner ∪ E.outer
  · obtain ⟨d', p, h2, h3, h4, h5⟩ := h.exists_matches_of_isSide ⟨hd, h1⟩
    exact ⟨d', p, h2.1, .inl h3, h5.imp_right fun h6 => ⟨h6.1, h6.2.1⟩, h4, fun h6 => (h6 h1).elim⟩
  · obtain ⟨d', p, h2, h3, h4, h5⟩ := h.exists_matches_of_isSide (d := d.swap)
      ⟨hd.symm, (hmem _ _ hd).resolve_left h1⟩
    obtain ⟨h6, h7, h8⟩ := h5.resolve_left fun h6 => h1 (h.vertices.mem_left h6)
    exact ⟨d'.swap, p, h2.1.symm, .inr ⟨h6, h7⟩, .inl h3, h4.congr
      (Subgroup.ext fun _ => smul_swap_eq_iff.symm) (Subgroup.ext fun _ => smul_swap_eq_iff),
        fun _ => h8⟩

end IsSideMatching

end Sides

end UniversalPairing
