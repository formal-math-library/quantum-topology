/-
The state integral of the figure-eight knot.
-/
import Canon.KnotResurgence.StateIntegral
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightValue

/-!
# The state integral of the figure-eight knot

For the datum of Dimofte and Garoufalidis the state integral on the line of the parameters `(k, 0)`
and `(k', 0)` is the one-dimensional integral of Garoufalidis, Gu and Mariño, up to a factor, and
their formula gives its value.

## Main results

* `NeumannZagierDatum.FigureEight.hasStateIntegral_pair_iff`
* `NeumannZagierDatum.FigureEight.hasReducedValue_pair_iff`
* `NeumannZagierDatum.FigureEight.hasStateIntegral_zero`
-/

noncomputable section

open Complex

open Supplements.FigureEight (pairValue)

open Supplements.StateIntegral (IsContinued)

open FurtherTheorems.StateIntegral.FigureEight (HasMatrices inv_B_mulVec_sub pair pair_eta
  quadraticMatrix_eq)

open scoped Matrix Real

namespace NeumannZagierDatum.FigureEight

variable {D : NeumannZagierDatum Bool} {b s v : ℂ} {k k' : ℤ}

/-- The state integral of the figure-eight knot has the quadratic form `(x₁ + x₂)²`. -/
theorem hasStateIntegral_iff (hD : HasMatrices D) {l m : Bool → ℤ} : D.HasStateIntegral b l m s ↔
    IsContinued (Matrix.of fun _ _ => 1) (fun t j => t * l j - 1 / 2)
      (fun t j => t * m j + 1 / 2) b s := by
  refine (and_iff_right (by rw [hD.B]; decide)).trans ?_
  simp only [inv_B_mulVec_sub hD, quadraticMatrix_eq hD, Pi.smul_apply, smul_eq_mul, mul_neg_one,
    sub_neg_eq_add, ← sub_eq_add_neg, inv_eq_one_div (2 : ℂ)]
  rfl

/-- **The one-dimensional integral of Garoufalidis, Gu and Mariño** for `A = 1`, `B = 2` and the
parameters `k`, `k'` is the state integral for `(k, 0)` and `(k', 0)`, up to a factor. -/
theorem hasStateIntegral_pair_iff (hD : HasMatrices D) :
    D.HasStateIntegral b (pair k 0) (pair k' 0)
        (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) ↔
      FurtherTheorems.StateIntegral.HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k)
        (fun _ => k') b s := by
  rw [hasStateIntegral_iff hD, Supplements.FigureEight.isContinued_pair_iff]

/-- **The formula of Garoufalidis, Gu and Mariño** for the parameters `(k, 0)` and `(k', 0)`. -/
theorem hasReducedValue_pair_iff (hD : HasMatrices D) (hb : 0 < (b ^ 2).im) :
    D.HasReducedValue b (pair k 0) (pair k' 0) v ↔ 0 < b.re ∧ v = pairValue b k k' := by
  rw [← Supplements.FigureEight.isContinued_pair_iff_eq hb, ← hasStateIntegral_iff hD,
    HasReducedValue]
  simp

/-- **The state integral at real `b`** is a multiple of the one-dimensional one for
`(A, B) = (1, 2)`. -/
theorem hasStateIntegral_zero (hD : HasMatrices D) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) : D.HasStateIntegral b 0 0
      (exp (-(π * I * (4 * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) + 9) / 12)) *
        StateIntegral.value 1 2 b ε) := by
  rw [← pair_eta 0]
  refine (hasStateIntegral_pair_iff hD).2 ?_
  simpa using FurtherTheorems.StateIntegral.hasStateIntegral_value one_pos one_lt_two hb hε hε'

end NeumannZagierDatum.FigureEight

end
