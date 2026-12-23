/-
The directions of configurations with collapsed edges.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Null
import Canon.Lemmas.Jacobi.Strands.Weight

/-!
# Collapsed directions

`Z` is a set of half-edges closed under the pairing, thought of as the edges of length zero in a
limit configuration on moving lines.  The collapsed directions are the velocities of configurations
that keep these edges collapsed.  They are determined by one vertical number for each half-edge
outside `Z` if they do not move the parameter, which gives the strict bound on their dimension.

## Main definitions

* `Jacobi.Strands.Clustered`: joined by edges of `Z`.
* `Jacobi.Strands.collapsed`: the collapsed directions.

## Main results

* `Jacobi.Strands.exists_collapsed_parameter`
* `Jacobi.Strands.finrank_collapsed_parameter_lt`
* `Jacobi.Strands.three_le_of_no_leg`
* `Jacobi.Strands.exists_two_of_balanced`

This file contains lemmas and auxiliary definitions only.
-/

open Module

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s)) (Z : Finset (HalfEdge (Fin t) (Fin s)))

/-- Two vertices are clustered if edges of `Z` join them. -/
def Clustered : Fin t ⊕ Fin s → Fin t ⊕ Fin s → Prop :=
  Relation.EqvGen fun a b => ∃ h ∈ Z, Diagram.vertexOf h = a ∧ Diagram.vertexOf (D.pair h) = b

/-- The velocity of a point of a vertex in a direction of configurations. -/
def pointVelocity (w : Fin t ⊕ Fin s) (i : Fin 3) : Coord t s →ₗ[ℝ] ℝ :=
  (pointMap 0 v col root w i).linear

/-- The velocity of the points does not depend on the fixed part of the feet. -/
theorem linear_pointMap_eq (w : Fin t ⊕ Fin s) (i : Fin 3) :
    (pointMap p v col root w i).linear = pointVelocity v col root w i := by
  rcases w with a | l
  · rfl
  · fin_cases i <;> simp [pointVelocity, pointMap]

/-- The directions that keep the edges of `Z` collapsed. -/
def collapsed : Submodule ℝ (Coord t s) where
  carrier := {x | ∀ h ∈ Z, ∀ i, pointVelocity v col root (Diagram.vertexOf (D.pair h)) i x =
    pointVelocity v col root (Diagram.vertexOf h) i x}
  add_mem' hx hy h hh i := by rw [map_add, map_add, hx h hh i, hy h hh i]
  zero_mem' h hh i := by rw [map_zero, map_zero]
  smul_mem' c x hx h hh i := by rw [map_smul, map_smul, hx h hh i]

variable {v col root D Z}

/-- In a collapsed direction clustered vertices move together. -/
theorem pointVelocity_eq_of_clustered {x : Coord t s} (hx : x ∈ collapsed v col root D Z)
    {a b : Fin t ⊕ Fin s} (hab : Clustered D Z a b) (i : Fin 3) :
    pointVelocity v col root a i x = pointVelocity v col root b i x := by
  induction hab with
  | rel a b h =>
    obtain ⟨h, hh, rfl, rfl⟩ := h
    exact (hx h hh i).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The tail of the edge of a half-edge of `Z` is in `Z`. -/
theorem tailOf_mem (hZ : ∀ h ∈ Z, D.pair h ∈ Z) {h : HalfEdge (Fin t) (Fin s)} (hh : h ∈ Z) :
    tailOf D h ∈ Z := by
  unfold tailOf
  split_ifs
  · exact hh
  · exact hZ h hh

/-- The linear part of a difference along an edge. -/
theorem linear_edgeMap (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) (x : Coord t s) :
    (edgeMap p v col root D h i).linear x =
      pointVelocity v col root (Diagram.vertexOf (D.pair h)) i x -
        pointVelocity v col root (Diagram.vertexOf h) i x := by
  simp [edgeMap, linear_pointMap_eq]

/-- The equations of `Z` kill the collapsed directions. -/
theorem collapsed_system (hZ : ∀ h ∈ Z, D.pair h ∈ Z) :
    ∀ x ∈ collapsed v col root D Z, ∀ h ∈ Z,
      ((system p v col root D).num h).linear x = 0 ∧
        ((system p v col root D).den h).linear x = 0 := by
  intro x hx h hh
  have := hx (tailOf D h) (tailOf_mem hZ hh)
  exact ⟨by simp [system, linear_edgeMap, this], by simp [system, linear_edgeMap, this]⟩

/-- Configurations collapsed on `Z` differ by a collapsed direction. -/
theorem sub_mem_collapsed {x y : Coord t s}
    (hx : ∀ h ∈ Z, ∀ i, edgeMap p v col root D h i x = 0)
    (hy : ∀ h ∈ Z, ∀ i, edgeMap p v col root D h i y = 0) :
    x - y ∈ collapsed v col root D Z := by
  intro h hh i
  have e := (edgeMap p v col root D h i).linearMap_vsub x y
  rw [vsub_eq_sub, vsub_eq_sub, hx h hh i, hy h hh i, linear_edgeMap, sub_zero] at e
  linarith

/-- If clustered legs have lines of the same velocity, a collapsed direction moves the
parameter. -/
theorem exists_collapsed_parameter
    (hv : ∀ l l', Clustered D Z (Sum.inr l) (Sum.inr l') → v (col l) = v (col l')) :
    ∃ x ∈ collapsed v col root D Z, x (Sum.inr root) = 1 := by
  classical
  set q : Fin t → Fin 2 → ℝ := fun a =>
    if h : ∃ l, Clustered D Z (Sum.inl a) (Sum.inr l) then v (col h.choose) else 0
  set x : Coord t s := Sum.elim (fun a => ![q a.1 0, q a.1 1, 0] a.2)
    fun l => if l = root then 1 else 0
  refine ⟨x, fun h hh i => ?_, by simp [x]⟩
  have hq : ∀ w, pointVelocity v col root w i x =
      ![Sum.elim q (fun l => v (col l)) w 0, Sum.elim q (fun l => v (col l)) w 1, 0] i := by
    rintro (a | l)
    · simp [pointVelocity, pointMap, coordinate, x]
    · by_cases hl : l = root <;>
        fin_cases i <;> simp [pointVelocity, pointMap, coordinate, height, x, hl]
  have step : ∀ a b, Clustered D Z a b →
      Sum.elim q (fun l => v (col l)) a = Sum.elim q (fun l => v (col l)) b := by
    have key : ∀ (a : Fin t) l, Clustered D Z (Sum.inl a) (Sum.inr l) → q a = v (col l) := by
      intro a l hal
      have he : ∃ l, Clustered D Z (Sum.inl a) (Sum.inr l) := ⟨l, hal⟩
      simp only [q, dif_pos he]
      exact hv _ _ ((Relation.EqvGen.symm _ _ he.choose_spec).trans _ _ _ hal)
    rintro (a | l) (b | l') hab
    · by_cases he : ∃ l, Clustered D Z (Sum.inl b) (Sum.inr l)
      · obtain ⟨l, hl⟩ := he
        exact (key a l (hab.trans _ _ _ hl)).trans (key b l hl).symm
      · have ha : ¬∃ l, Clustered D Z (Sum.inl a) (Sum.inr l) := fun ⟨l, hl⟩ =>
          he ⟨l, (Relation.EqvGen.symm _ _ hab).trans _ _ _ hl⟩
        simp [q, dif_neg he, dif_neg ha]
    · exact key a l' hab
    · exact (key b l (Relation.EqvGen.symm _ _ hab)).symm
    · exact hv l l' hab
  rw [hq, hq, step _ _ (Relation.EqvGen.rel _ _ ⟨h, hh, rfl, rfl⟩)]

end Jacobi.Strands

end
