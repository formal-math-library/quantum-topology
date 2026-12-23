import Canon.Lemmas.Knot.RectSurface.Model.Loop
import Canon.Published3.Geometry.HyperellipticCurve

/-!
# The spine model as a hyperelliptic curve

The model surface of a knot spine is the plane curve with the equation `y * y = p x`, where `p` is
the product of the factors `x - a j` for the first `2 g + 1` members of a sequence of real numbers.
It is the affine hyperelliptic curve of this polynomial.

## Main results

* `equation_eq`: the equation of the model is the value of the hyperelliptic polynomial.
* `curve_eq`: the model is the affine hyperelliptic curve.
-/

open Polynomial

namespace Published3.Links.HyperellipticCurve

variable {g : ℕ} {a : ℕ → ℝ}

/-- The polynomial with the roots `a 0`, …, `a (2 g)`. -/
noncomputable def rootPolynomial (g : ℕ) (a : ℕ → ℝ) : ℂ[X] :=
  ∏ j ∈ Finset.range (2 * g + 1), (X - C (a j : ℂ))

/-- The equation of the model is the value of the **hyperelliptic polynomial**. -/
theorem equation_eq (q : ℂ × ℂ) : Knot.SpineModel.equation g a q =
    (hyperellipticPolynomial (rootPolynomial g a)).evalEval q.1 q.2 := by
  simp only [Knot.SpineModel.equation, Knot.SpineModel.poly, hyperellipticPolynomial, evalEval_sub,
    evalEval_pow, evalEval_X, evalEval_C, rootPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  rw [sq]

/-- The model is the **affine hyperelliptic curve**. -/
theorem curve_eq :
    Knot.SpineModel.curve g a = affineHyperellipticCurve (rootPolynomial g a) := by
  ext q
  simp only [Knot.SpineModel.curve, affineHyperellipticCurve, Set.mem_ofPred_eq, equation_eq]

end Published3.Links.HyperellipticCurve
