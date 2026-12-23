/-
A smooth turn of the plane about the origin with compact support.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The smooth turn

The turn by an angle is the rotation by this angle on the disc of radius `3 / 20` and the
identity outside the disc of radius `1 / 5`, and it is smooth in the angle and the point.

## Main definitions

* `BordismPresentation.ModularFunctor.smoothTurn`: the turn.
-/

open Set Function Metric RibbonGraphB
open scoped ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The turn by the angle `θ`, damped between the radii `3 / 20` and `1 / 5`. -/
def smoothTurn (θ : ℝ) (y : ℂ) : ℂ :=
  y * Complex.exp ((θ * (1 - smoothStep (9 / 400) (1 / 25) (Complex.normSq y)) : ℝ) * Complex.I)

theorem contDiff_smoothTurn : ContDiff ℝ ∞ (uncurry smoothTurn) := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.normSq p.2 := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
      (Complex.reCLM.contDiff.comp contDiff_snd)).add
        ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  exact contDiff_snd.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp hn)))).mul contDiff_const).cexp

theorem continuous_smoothTurn (θ : ℝ) : Continuous (smoothTurn θ) :=
  (contDiff_smoothTurn.comp (contDiff_const.prodMk contDiff_id)).continuous

@[simp]
theorem norm_smoothTurn (θ : ℝ) (y : ℂ) : ‖smoothTurn θ y‖ = ‖y‖ := by
  rw [smoothTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp]
theorem smoothTurn_zero (y : ℂ) : smoothTurn 0 y = y := by
  simp [smoothTurn]

theorem smoothTurn_neg (θ : ℝ) (y : ℂ) : smoothTurn (-θ) (smoothTurn θ y) = y := by
  rw [smoothTurn, Complex.normSq_eq_norm_sq, norm_smoothTurn, ← Complex.normSq_eq_norm_sq,
    smoothTurn, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- Inside the turn is the rotation. -/
theorem smoothTurn_of_le (θ : ℝ) {y : ℂ} (hy : ‖y‖ ≤ 3 / 20) :
    smoothTurn θ y = y * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [smoothTurn, smoothStep_of_le (by norm_num)
    (by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y]), sub_zero, mul_one]

/-- Outside the turn is the identity. -/
theorem smoothTurn_of_ge (θ : ℝ) {y : ℂ} (hy : 1 / 5 ≤ ‖y‖) : smoothTurn θ y = y := by
  rw [smoothTurn, smoothStep_of_ge (by norm_num)
    (by rw [Complex.normSq_eq_norm_sq]; nlinarith), sub_self, mul_zero]
  simp

end BordismPresentation.ModularFunctor

end
