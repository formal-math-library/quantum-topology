/-
Lattice links and pushing an edge across a square: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.SquareMove
import Canon.Published2.LatticeLink

/-!
# Lattice links

The proofs give a lattice link by a list of vertices for every component, and draw the vertex
`(x, y, z)` at the point `(y, x, z)`.  The official notions take the cyclic lists of these points.

## Main definitions and results

* `Published2.Links.LatticeLink.cycles`: the cyclic lists of points of lists of vertices.
* `Published2.Links.LatticeLink.isLatticeLink_iff`: the same lists form lattice links.
* `Published2.Links.LatticeLink.carrier_latticeLink`: the two polygonal links have the same points.
* `Published2.Links.LatticeLink.isEdgePush_iff`: the pushes of an edge across a square are the same.
-/

open Grid.Cubical

namespace Published2.Links.LatticeLink

variable {n : ℕ}

/-- The point of `ℤ³` at which a vertex of the proofs is drawn: the drawing exchanges the first two
coordinates. -/
def toPoint (v : Vertex) : Fin 3 → ℤ :=
  ![v.y, v.x, v.z]

/-- The vertices of the proofs are the points of `ℤ³`. -/
def pointEquiv : Vertex ≃ (Fin 3 → ℤ) where
  toFun := toPoint
  invFun a := ⟨a 1, a 0, a 2⟩
  left_inv _ := rfl
  right_inv a := by ext k; fin_cases k <;> rfl

/-- The cyclic lists of points of `ℤ³` given by the lists of vertices. -/
def cycles (P : Fin n → List Vertex) (i : Fin n) : Cycle (Fin 3 → ℤ) :=
  (P i : Cycle Vertex).map pointEquiv

/-- Two vertices are neighbours if and only if their points are at distance one. -/
theorem adjacent_iff (v w : Vertex) :
    Adjacent v w ↔ ∑ k, |pointEquiv w k - pointEquiv v k| = 1 := by
  change _ ↔ ∑ k, |toPoint w k - toPoint v k| = 1
  simp only [Adjacent, Fin.sum_univ_three, toPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.abs_eq_natAbs]
  omega

/-- A list is a chain when all pairs of successive entries are related. -/
theorem isChain_cons_append_iff {α : Type*} (r : α → α → Prop) (b : α) (l : List α) (a : α) :
    List.IsChain r (a :: (l ++ [b])) ↔ ∀ e ∈ (a :: l).zip (l ++ [b]), r e.1 e.2 := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simp [ih]

/-- A cyclic list is a chain when all pairs of successive entries are related. -/
theorem chain_coe_iff {α : Type*} (r : α → α → Prop) (l : List α) :
    (l : Cycle α).Chain r ↔ ∀ e ∈ l.zip (l.rotate 1), r e.1 e.2 := by
  cases l with
  | nil => simp
  | cons a l => rw [Cycle.chain_coe_cons, isChain_cons_append_iff, List.rotate_cons_succ,
      List.rotate_zero]

/-- **Lattice links in the proofs are the official lattice links**: lists of vertices form one in
the sense of the proofs if and only if the cyclic lists of their points do in the official sense. -/
theorem isLatticeLink_iff (P : Fin n → List Vertex) :
    Grid.Cubical.IsLatticeLink P ↔ Published2.LatticeLink.IsLatticeLink (cycles P) := by
  have hchain : ∀ i, ((cycles P i).Chain fun a b => ∑ k, |b k - a k| = 1) ↔
      ∀ e ∈ (P i).zip ((P i).rotate 1), Adjacent e.1 e.2 := fun i => by
    rw [cycles, Cycle.chain_map, chain_coe_iff]
    simp only [adjacent_iff]
  have hmem : ∀ i v, pointEquiv v ∈ cycles P i ↔ v ∈ P i := fun i v => by simp [cycles]
  have hnodup : ∀ i, (cycles P i).Nodup ↔ (P i).Nodup := fun i => by
    simp [cycles, List.nodup_map_iff pointEquiv.injective]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => by simpa [cycles] using h1 i, fun i => (hchain i).2 (h4 i),
      fun i => (hnodup i).2 (h2 i), fun {i j} hij a ha => ?_⟩
    obtain ⟨v, rfl⟩ := pointEquiv.surjective a
    rw [hmem] at ha ⊢
    exact h3 i j hij v ha
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => by simpa [cycles] using h1 i, fun i => (hnodup i).1 (h3 i),
      fun i j hij v hv => ?_, fun i => (hchain i).1 (h2 i)⟩
    rw [← hmem] at hv ⊢
    exact h4 hij hv

/-- A pair of successive entries of a cyclic list with more than one entry is the beginning of a
list that represents it. -/
theorem mem_zip_rotate_iff {α : Type*} {L : List α} (hL : L.length ≠ 1) {v w : α} :
    (v, w) ∈ L.zip (L.rotate 1) ↔ ∃ l : List α, (L : Cycle α) = (v :: w :: l : List α) := by
  have hrot : ∀ k, (L.rotate k).zip ((L.rotate k).rotate 1) = (L.zip (L.rotate 1)).rotate k :=
    fun k => by
      rw [List.zip_eq_zipWith, List.zip_eq_zipWith,
        List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate,
        add_comm]
  constructor
  · intro h
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 h
    have h1 : ((L.rotate k).zip ((L.rotate k).rotate 1)).head? = some (v, w) := by
      rw [hrot, List.head?_rotate hk, List.getElem?_eq_getElem hk, hkv]
    have h2 : (L.rotate k).length ≠ 1 := by rwa [List.length_rotate]
    match hm : L.rotate k, h2 with
    | [], _ => simp [hm] at h1
    | x :: y :: l, _ =>
      rw [hm] at h1
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
        List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨l, Cycle.coe_eq_coe.2 ⟨k, hm⟩⟩
  · rintro ⟨l, h⟩
    obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.1 h
    rw [← List.mem_rotate (n := k), ← hrot, hk]
    simp [List.rotate_cons_succ]

/-- The point of `ℤ³` of a vertex, in space. -/
theorem latticePoint_eq (v : Vertex) :
    latticePoint v = !₂[(pointEquiv v 0 : ℝ), pointEquiv v 1, pointEquiv v 2] :=
  rfl

/-- The cyclic list of points of a component is that of a list of vertices if and only if the list
of the component is this list up to a rotation. -/
theorem cycles_eq_iff {P : Fin n → List Vertex} {i : Fin n} {l : List Vertex} :
    cycles P i = (l.map pointEquiv : List _) ↔ (P i : Cycle Vertex) = l := by
  rw [cycles, ← Cycle.map_coe]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg (Cycle.map pointEquiv.symm) h
  simpa using h'

/-- **The polygonal link of the proofs is the official one**, as a set of points, for all lists of
vertices none of which has exactly one entry, so for all lattice links. -/
theorem carrier_latticeLink {P : Fin n → List Vertex} (hP : ∀ i, (P i).length ≠ 1) :
    (latticeLink P).carrier = Published2.LatticeLink.carrier (cycles P) := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨i, f, hf, rfl⟩ := exists_of_mem_edges_latticeLink he
    obtain ⟨l, hl⟩ := (mem_zip_rotate_iff (hP i)).1 hf
    exact ⟨i, pointEquiv f.1, pointEquiv f.2, l.map pointEquiv, cycles_eq_iff.2 hl, hx⟩
  · rintro ⟨i, a, b, l, h, hx⟩
    obtain ⟨v, rfl⟩ := pointEquiv.surjective a
    obtain ⟨w, rfl⟩ := pointEquiv.surjective b
    obtain ⟨l, rfl⟩ := List.map_surjective_iff.2 pointEquiv.surjective l
    have hf := (mem_zip_rotate_iff (hP i)).2 ⟨l, cycles_eq_iff.1 h⟩
    refine ⟨(latticePoint v, latticePoint w), ⟨i, ?_⟩, hx⟩
    rw [latticeLink, edgeList_map_latticePoint]
    exact List.mem_map_of_mem hf

/-- A square of the lattice is an edge pushed along a unit vector orthogonal to it. -/
theorem isSquareCycle_iff {a b c d : Vertex} (hab : Adjacent a b) :
    IsSquareCycle a b c d ↔ ∃ e : Fin 3 → ℤ, ∑ k, |e k| = 1 ∧
      ∑ k, e k * (pointEquiv b k - pointEquiv a k) = 0 ∧
      pointEquiv c = pointEquiv a + e ∧ pointEquiv d = pointEquiv b + e := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h.coords
    refine ⟨pointEquiv c - pointEquiv a, (adjacent_iff a c).1 h.ac, ?_, by simp, ?_⟩
    · change ∑ k, (toPoint c k - toPoint a k) * (toPoint b k - toPoint a k) = 0
      have hx : (c.x - a.x) * (b.x - a.x) = 0 := by rcases h4 with h | h <;> simp [h]
      have hy : (c.y - a.y) * (b.y - a.y) = 0 := by rcases h5 with h | h <;> simp [h]
      have hz : (c.z - a.z) * (b.z - a.z) = 0 := by rcases h6 with h | h <;> simp [h]
      simp [Fin.sum_univ_three, toPoint, hx, hy, hz]
    · change toPoint d = toPoint b + (toPoint c - toPoint a)
      ext k
      fin_cases k <;> simp [toPoint, h1, h2, h3] <;> ring
  · rintro ⟨e, h1, h2, hc, hd⟩
    have h0 : ∑ k, e k * e k ≠ 0 := fun h => by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (e k)).1 h
      rw [Finset.sum_eq_zero fun k hk => by rw [mul_self_eq_zero.1 (h3 k hk), abs_zero]] at h1
      exact zero_ne_one h1
    refine ⟨hab, (adjacent_iff a c).2 (by simpa [hc] using h1),
      (adjacent_iff c d).2 (by simpa [hc, hd] using (adjacent_iff a b).1 hab),
      (adjacent_iff d b).2 (by simpa [hd] using h1), ?_, ?_⟩
    · rintro rfl
      refine h0 ?_
      simpa [hd] using h2
    · rintro rfl
      refine h0 ?_
      simpa [hc] using h2

/-- **Pushing an edge of a lattice link across a square is the same move in the two versions**: the
official pushes of the lattice link of `P` are the cyclic lists of the pushes of `P` in the sense of
the proofs. -/
theorem isEdgePush_iff {P : Fin n → List Vertex} (hP : Grid.Cubical.IsLatticeLink P)
    (c : Fin n → Cycle (Fin 3 → ℤ)) :
    Published2.LatticeLink.IsEdgePush (cycles P) c ↔ ∃ P', IsSquarePush P P' ∧ cycles P' = c := by
  have hmem : ∀ i v, pointEquiv v ∈ cycles P i ↔ v ∈ P i := fun i v => by simp [cycles]
  have hab : ∀ {i a b l}, (P i : Cycle Vertex) = (a :: b :: l : List Vertex) → Adjacent a b :=
    fun {i a b l} h => hP.adjacent i _ ((mem_zip_rotate_iff (by have := hP.three_le i; omega)).2
      ⟨l, h⟩)
  constructor
  · rintro ⟨i, a, b, e, l, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨a, rfl⟩ := pointEquiv.surjective a
    obtain ⟨b, rfl⟩ := pointEquiv.surjective b
    obtain ⟨l, rfl⟩ := List.map_surjective_iff.2 pointEquiv.surjective l
    obtain ⟨v, hv⟩ := pointEquiv.surjective (pointEquiv a + e)
    obtain ⟨w, hw⟩ := pointEquiv.surjective (pointEquiv b + e)
    have h7 := cycles_eq_iff (l := a :: b :: l).1 h4
    refine ⟨Function.update P i (a :: v :: w :: b :: l), ⟨i, a, b, v, w, l, Cycle.coe_eq_coe.1 h7,
      (isSquareCycle_iff (hab h7)).2 ⟨e, h1, h2, hv, hw⟩, fun j => ?_, rfl⟩, funext fun j => ?_⟩
    · rw [← hmem, ← hmem, hv, hw]
      exact h3 j
    · rcases eq_or_ne j i with rfl | hj
      · rw [h5, ← hv, ← hw]
        exact cycles_eq_iff (l := a :: v :: w :: b :: l).2 (by rw [Function.update_self])
      · rw [h6 j hj, cycles, cycles, Function.update_of_ne hj]
  · rintro ⟨P', ⟨i, a, b, v, w, l, h1, h2, h3, rfl⟩, rfl⟩
    have h7 : (P i : Cycle Vertex) = (a :: b :: l : List Vertex) := Cycle.coe_eq_coe.2 h1
    obtain ⟨e, he1, he2, hv, hw⟩ := (isSquareCycle_iff (hab h7)).1 h2
    refine ⟨i, pointEquiv a, pointEquiv b, e, l.map pointEquiv, he1, he2, fun j => ?_,
      cycles_eq_iff (l := a :: b :: l).2 h7, ?_, fun j hj => ?_⟩
    · rw [← hv, ← hw, hmem, hmem]
      exact h3 j
    · rw [← hv, ← hw]
      exact cycles_eq_iff (l := a :: v :: w :: b :: l).2 (by rw [Function.update_self])
    · rw [cycles, cycles, Function.update_of_ne hj]

end Published2.Links.LatticeLink
