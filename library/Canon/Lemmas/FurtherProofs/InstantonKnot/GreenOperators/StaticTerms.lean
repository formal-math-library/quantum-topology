/-
The Green operators of static operators with bounded terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticInverse

/-!
# Constant terms over a line

Let `G` be the inverse of a symmetric static operator `A`. If `A + β` has an inverse, too, then
`d/dt + A + β` has an inverse over the line.

## Main results

* `FurtherProofs.InstantonKnot.timeGreen_sub_apply_timeGreen`: the equation of the resolvents.
* `FurtherProofs.InstantonKnot.isInvertible_greenOperator_timeGreen`: **constant terms**.
-/

open MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G G' β : H →L[ℝ] H}

/-- **The equation of the resolvents.** -/
theorem timeGreen_sub_apply_timeGreen (hG : G.toLinearMap.IsSymmetric)
    (hG' : G'.toLinearMap.IsSymmetric) (h : G - G' = G ∘L β ∘L G') (y : SquarePaths H) :
    timeGreen G (y - β.compLpL 2 volume (timeGreen G' y)) = timeGreen G' y := by
  refine induction_staticMap hG' (P := fun y =>
    timeGreen G (y - β.compLpL 2 volume (timeGreen G' y)) = timeGreen G' y)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) y
  rw [timeGreen_apply hG', hx.staticInverse_eq hG', add_sub_right_comm, add_comm]
  refine (hx.compLpL G').timeGreen_eq hG ?_
  have h1 := congrArg (fun A : H →L[ℝ] H => A.compLpL 2 volume x) h
  simp only [sub_compLpL] at h1
  rw [map_sub, compLpL_compLpL, compLpL_compLpL, ContinuousLinearMap.comp_assoc, ← h1,
    sub_sub_cancel]

omit [CompleteSpace H] in
private theorem greenOperator_const_apply (R : SquarePaths H →L[ℝ] SquarePaths H) (β : H →L[ℝ] H)
    (y : SquarePaths H) :
    greenOperator R (.const ℝ β) y = y + β.compLpL 2 volume (R y) :=
  congrArg (y + ·) (fibreMul_const β (R y))

/-- **Constant terms.** If the static operator with a term is invertible, then it is so over the
line. -/
theorem isInvertible_greenOperator_timeGreen (hG : G.toLinearMap.IsSymmetric)
    (hβ : β.toLinearMap.IsSymmetric) (h : (.id ℝ H + β ∘L G : H →L[ℝ] H).IsInvertible) :
    (greenOperator (timeGreen G) (.const ℝ β)).IsInvertible := by
  obtain ⟨e, he⟩ := h
  have h1 (u : H) : e u = u + β (G u) := congrArg (fun A : H →L[ℝ] H => A u) he
  let G' : H →L[ℝ] H := G ∘L e.symm.toContinuousLinearMap
  have h2 (u : H) : G' (e u) = G u := congrArg G (e.symm_apply_apply u)
  have hG' : G'.toLinearMap.IsSymmetric := fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    have h3 : ⟪G u, v⟫ = ⟪u, G v⟫ := hG u v
    have h4 : ⟪β (G u), G v⟫ = ⟪G u, β (G v)⟫ := hβ (G u) (G v)
    simp only [ContinuousLinearMap.coe_coe, h2]
    rw [h1, h1, inner_add_right, inner_add_left, h3, h4]
  have h3 : G - G' = G ∘L β ∘L G' := by
    ext x
    obtain ⟨u, rfl⟩ := e.surjective x
    change G (e u) - G' (e u) = G (β (G' (e u)))
    rw [h2, h1, map_add, add_sub_cancel_left]
  have h4 : G' - G = G' ∘L (-β) ∘L G := by
    ext x
    have h5 := h2 x
    rw [h1, map_add] at h5
    change G' x - G x = G' (-β (G x))
    rw [map_neg, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, h5, sub_self]
  refine .of_inverse (g := greenOperator (timeGreen G') (.const ℝ (-β))) ?_ ?_ <;> ext1 y
  · have h5 := timeGreen_sub_apply_timeGreen hG hG' h3 y
    rw [ContinuousLinearMap.comp_apply, greenOperator_const_apply _ (-β), neg_compLpL,
      ← sub_eq_add_neg, greenOperator_const_apply, h5, sub_add_cancel,
      ContinuousLinearMap.id_apply]
  · have h5 := timeGreen_sub_apply_timeGreen hG' hG h4 y
    rw [neg_compLpL, sub_neg_eq_add] at h5
    rw [ContinuousLinearMap.comp_apply, greenOperator_const_apply _ β, greenOperator_const_apply,
      h5, neg_compLpL, add_neg_cancel_right, ContinuousLinearMap.id_apply]

end FurtherProofs.InstantonKnot
