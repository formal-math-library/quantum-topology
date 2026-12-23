/-
The determinants of the frames at the faces and in the tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Decoration
import Canon.Lemmas.TuraevViro.EdgeClasses

/-!
# Frames at faces and tetrahedra

Every edge of a face is an edge of both tetrahedra at the face and every edge of a tetrahedron
lies on two of its sides, so an edge is met as often by the faces as by the tetrahedra.  Hence
the product over the faces of the squared determinants of the three nilpotent vectors is the
product over the tetrahedra of the squares of the six areas.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.prod_face_det_sq`: the products.
-/

noncomputable section

open Finset Equiv Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace Decoration

variable (D : T.Decoration)

/-- The squared area of an edge of a tetrahedron. -/
def areaSq (t : T.Tet) (s : TetEdge) : ℂ :=
  D.w t (s.1.min' (card_pos.1 (by rw [s.2]; norm_num)))
    (s.1.max' (card_pos.1 (by rw [s.2]; norm_num))) ^ 2

/-- The squared area at two vertices. -/
theorem areaSq_join (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    D.areaSq t (TetEdge.join a b) = D.w t a b ^ 2 := by
  have key : ∀ a b : Fin 4, a ≠ b → ∀ hn hn',
      ((TetEdge.join a b).1.min' hn = a ∧ (TetEdge.join a b).1.max' hn' = b) ∨
      ((TetEdge.join a b).1.min' hn = b ∧ (TetEdge.join a b).1.max' hn' = a) := by decide
  rcases key a b h (card_pos.1 (by rw [(TetEdge.join a b).2]; norm_num))
    (card_pos.1 (by rw [(TetEdge.join a b).2]; norm_num)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [areaSq, h1, h2]
  · rw [areaSq, h1, h2, D.w_swap t a b, neg_sq]

/-- The squared area of an edge of the triangulation. -/
def edgeAreaSq : T.Edge → ℂ :=
  Quot.lift (fun x => D.areaSq x.1 x.2) fun ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hs, ht', hs'⟩ => by
    simp only at ht ht' hs hs'
    subst ht ht'
    obtain ⟨a, c, hac, rfl⟩ := TetEdge.exists_join s
    obtain rfl : s' = TetEdge.join (T.perm f a) (T.perm f c) := by
      rw [← TetEdge.map_join _ _ _ hac]
      exact Subtype.ext hs'
    have hmem : a ∈ (TetEdge.join a c).1 ∧ c ∈ (TetEdge.join a c).1 := by
      simp [TetEdge.join, TetEdge.mk', hac]
    have ha : a ≠ (T.side (f, false)).2 := fun e => hs (e ▸ hmem.1)
    have hc : c ≠ (T.side (f, false)).2 := fun e => hs (e ▸ hmem.2)
    have h := D.w_glue_sq (T.side (f, false)).1 ha hc
    rw [neighbourSide_side_false, gluingPerm_side_false] at h
    rw [D.areaSq_join _ hac, D.areaSq_join _ ((T.perm f).injective.ne hac), h]

/-- The squared area of an edge at two vertices of a tetrahedron. -/
theorem edgeAreaSq_joinEdge (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    D.edgeAreaSq (T.joinEdge t a b) = D.w t a b ^ 2 :=
  D.areaSq_join t h

/-- The determinant of the frame at a side. -/
def sideDet (t : T.Tet) (b : Fin 4) : ℂ :=
  (Matrix.of fun i => sqVec (D.v t (b.succAbove i))).det

/-- The squared determinant at a side is the product of its three squared areas. -/
theorem sideDet_sq (t : T.Tet) (b : Fin 4) :
    D.sideDet t b ^ 2 =
      ∏ s : TetEdge with b ∉ s.1, D.edgeAreaSq (T.edge t s) := by
  have hset : ∀ b : Fin 4, ({s | b ∉ s.1} : Finset TetEdge) =
      {TetEdge.join (b.succAbove 0) (b.succAbove 1), TetEdge.join (b.succAbove 1) (b.succAbove 2),
        TetEdge.join (b.succAbove 2) (b.succAbove 0)} ∧
      TetEdge.join (b.succAbove 0) (b.succAbove 1) ≠ TetEdge.join (b.succAbove 1) (b.succAbove 2) ∧
      TetEdge.join (b.succAbove 0) (b.succAbove 1) ≠ TetEdge.join (b.succAbove 2) (b.succAbove 0) ∧
      TetEdge.join (b.succAbove 1) (b.succAbove 2) ≠ TetEdge.join (b.succAbove 2) (b.succAbove 0) :=
    by decide
  obtain ⟨e, n1, n2, n3⟩ := hset b
  rw [e, prod_insert (by simp [n1, n2]), prod_insert (by simpa using n3), prod_singleton]
  have hne : ∀ {i j : Fin 3}, i ≠ j → b.succAbove i ≠ b.succAbove j :=
    fun h => Fin.succAbove_right_injective.ne h
  show _ = D.edgeAreaSq (T.joinEdge t _ _) * (D.edgeAreaSq (T.joinEdge t _ _) *
    D.edgeAreaSq (T.joinEdge t _ _))
  rw [D.edgeAreaSq_joinEdge t (hne (by decide : (0 : Fin 3) ≠ 1)),
    D.edgeAreaSq_joinEdge t (hne (by decide : (1 : Fin 3) ≠ 2)),
    D.edgeAreaSq_joinEdge t (hne (by decide : (2 : Fin 3) ≠ 0))]
  rw [sideDet, show (fun i => sqVec (D.v t (b.succAbove i))) = ![sqVec (D.v t (b.succAbove 0)),
    sqVec (D.v t (b.succAbove 1)), sqVec (D.v t (b.succAbove 2))] from
      funext fun i => by fin_cases i <;> rfl, det_sqVec]
  simp only [w]
  ring

/-- **The frames at the faces and in the tetrahedra.** -/
theorem prod_face_det_sq :
    (∏ f : T.Face, D.sideDet (T.side (f, false)).1 (T.side (f, false)).2) ^ 2 *
      (∏ t, D.relCoeff t 0) ^ 2 = (∏ t, D.sideDet t 0) ^ 2 := by
  simp only [← prod_pow, D.sideDet_sq]
  have key := T.prod_tetEdge_eq_prod_face D.edgeAreaSq
  simp only [sideEdgeClasses, sideEdges, Multiset.map_map] at key
  rw [show (∏ f : T.Face, ∏ s : TetEdge with (T.side (f, false)).2 ∉ s.1,
      D.edgeAreaSq (T.edge (T.side (f, false)).1 s)) = ∏ t, ∏ s, D.edgeAreaSq (T.edge t s)
    from key.symm, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  rw [← prod_filter_mul_prod_filter_not univ (fun s : TetEdge => (0 : Fin 4) ∉ s.1)]
  have hset : ({s | ¬(0 : Fin 4) ∉ s.1} : Finset TetEdge) =
      {TetEdge.join 0 1, TetEdge.join 0 2, TetEdge.join 0 3} := by decide
  rw [hset, prod_insert (by decide), prod_insert (by decide), prod_singleton]
  show _ * (D.edgeAreaSq (T.joinEdge t _ _) * (D.edgeAreaSq (T.joinEdge t _ _) *
    D.edgeAreaSq (T.joinEdge t _ _))) * _ = _
  rw [D.edgeAreaSq_joinEdge t (by decide : (0 : Fin 4) ≠ 1),
    D.edgeAreaSq_joinEdge t (by decide : (0 : Fin 4) ≠ 2),
    D.edgeAreaSq_joinEdge t (by decide : (0 : Fin 4) ≠ 3), relCoeff,
    show (univ.erase (0 : Fin 4)) = {1, 2, 3} by decide, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  have h1 := D.w_ne t (by decide : (0 : Fin 4) ≠ 1)
  have h2 := D.w_ne t (by decide : (0 : Fin 4) ≠ 2)
  have h3 := D.w_ne t (by decide : (0 : Fin 4) ≠ 3)
  field_simp

end Decoration

end TuraevViro.GluedTetrahedra

end
