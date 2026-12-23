import Canon.Lemmas.Analysis.RadialCone
import Canon.Published3.Analysis.ConeOperator

/-!
# The radial primitive of a top form

On `ℝ⁴` the proofs write down a primitive of the form `g · det`, for a function `g`. It is the
official cone operator applied to this form.

## Main results

* `Published3.Links.ConeOperator.coneForm_agreement`
-/

namespace Published3.Links.ConeOperator

/-- **The radial primitive.** The three-form that the proofs attach to a function `g` on `ℝ⁴` is the
official cone operator on the four-form `g · det`. -/
theorem coneForm_agreement (g : (Fin 4 → ℝ) → ℝ) :
    RadialCone.coneForm g = coneOperator fun y => g y • RadialCone.detForm := by
  funext y
  refine (intervalIntegral.integral_smul_const (fun t => t ^ 3 * g (t • y))
    (RadialCone.sphereForm y)).symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
  ext v
  simp [RadialCone.sphereForm, mul_assoc]

end Published3.Links.ConeOperator
