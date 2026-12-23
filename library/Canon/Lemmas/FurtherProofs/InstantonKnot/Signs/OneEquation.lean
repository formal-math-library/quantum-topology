/-
Signs of operators with one further equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations

/-!
# Operators with one further equation

Let the kernel of an operator be a line.  With one further equation the operator becomes invertible
if the equation does not vanish on the line.  The sign of this operator changes with the sign of the
equation on the line.

## Main definition

* `FurtherProofs.InstantonKnot.lineSign`: the orientation of the line by the chosen basis.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.sign_eq_sign_apply_mul`: two equations.
* `FurtherProofs.InstantonKnot.Orientation.signOf_eq_mul_sign`: the sign of a problem with one
  condition.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The orientation of the line by the chosen basis. -/
def lineSign : ℤ := SignType.sign (∏ i, (finBasis ℝ ℝ).equivFun 1 i)

private theorem equivFun_one (i : Fin (finrank ℝ ℝ)) (x : ℝ) :
    (finBasis ℝ ℝ).equivFun x i = x * ∏ i, (finBasis ℝ ℝ).equivFun 1 i := by
  have : Subsingleton (Fin (finrank ℝ ℝ)) := by
    rw [finrank_self]
    infer_instance
  rw [Fintype.prod_subsingleton _ i, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, smul_eq_mul,
    mul_one]

theorem lineSign_eq_one_or : lineSign = 1 ∨ lineSign = -1 := by
  have h : ∏ i, (finBasis ℝ ℝ).equivFun 1 i ≠ 0 := fun h =>
    one_ne_zero ((finBasis ℝ ℝ).equivFun.map_eq_zero_iff.1 (funext fun i => by
      rw [equivFun_one i, h, mul_zero]
      rfl))
  rcases h.lt_or_gt with h | h
  · exact .inr (by rw [lineSign, sign_neg h]; rfl)
  · exact .inl (by rw [lineSign, sign_pos h]; rfl)

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
  {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 1 → ℝ)} {v : E}

/-- **The signs of two equations** on the same operator. -/
theorem Orientation.sign_eq_sign_apply_mul {p q : ℕ} {S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hp : p = 0) (hq : q = 1) (hS : corner S = D z) (hSi : S.IsInvertible) (hS' : corner S' = D z)
    (hSi' : S'.IsInvertible) (hv : D z v = 0) (h0 : 0 < (S (v, 0)).2 0) (i : Fin q) :
    o.sign z S' = SignType.sign ((S' (v, 0)).2 i) * o.sign z S := by
  subst hq
  have h1 : (Matrix.of fun i j : Fin 1 => (S' (v, 0)).2 i).det = (S' (v, 0)).2 i := by
    rw [Subsingleton.elim i 0]
    exact Matrix.det_fin_one _
  rw [← h1]
  exact o.sign_eq_sign_det_mul hp rfl hS hSi hS' hSi' (fun _ => hv) (by rwa [Matrix.det_fin_one])

/-- **The sign of a problem with one condition** and no parameters. -/
theorem Orientation.signOf_eq_mul_sign {L : Unit × E →L[ℝ] F × ℝ}
    (hL : .fst ℝ F ℝ ∘L L ∘L .inr ℝ Unit E = D z) (hLi : L.IsInvertible) (hS : corner S = D z)
    (hSi : S.IsInvertible) (hv : D z v = 0) (h0 : 0 < (S (v, 0)).2 0) :
    o.signOf z L = lineSign * SignType.sign (L ((), v)).2 * o.sign z S := by
  have i : Fin (finrank ℝ ℝ) := ⟨0, by rw [finrank_self]; exact one_pos⟩
  rw [signOf, o.sign_eq_sign_apply_mul finrank_zero_of_subsingleton (finrank_self ℝ) hS hSi
    ((corner_bordered L).trans hL) (isInvertible_bordered hLi) hv h0 i]
  have h1 : (bordered L (v, 0)).2 i = (finBasis ℝ ℝ).equivFun (L ((), v)).2 i := rfl
  rw [h1, equivFun_one, sign_mul, SignType.coe_mul, mul_comm (SignType.cast _ : ℤ), lineSign]

end FurtherProofs.InstantonKnot
