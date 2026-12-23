/-
Operators of second order in coordinates.
-/
import Canon.Lemmas.Parabolic.Manifold.Operator
import Canon.Published3.Analysis.SecondOrderOperator

/-!
# Operators of second order in coordinates

The proof of short-time existence for parabolic equations evaluates a second-order operator at a
point, from the values of its coefficients there and the Hessian of the function. This is the value
of the official operator along the coordinate fields.

## Main results

* `Published3.Links.SecondOrderOperator.coordOp_eq`: the values agree.
-/

namespace Published3.Links.SecondOrderOperator

/-- **The operator in coordinates is the official one along the coordinate fields**, at the points
where the function has a second derivative. -/
theorem coordOp_eq {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ (fderiv ℝ v) y) :
    Parabolic.coordOp (a y) (b y) (c y) v y =
      secondOrderOperator (fun i _ => EuclideanSpace.single i 1) a b c v y := by
  have h : ∀ e e' : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun x => fderiv ℝ v x e') y e = fderiv ℝ (fderiv ℝ v) y e e' := fun e e' => by
    simp [fderiv_clm_apply hv (differentiableAt_const e')]
  simp only [Parabolic.coordOp, secondOrderOperator, h, smul_eq_mul]

end Published3.Links.SecondOrderOperator
