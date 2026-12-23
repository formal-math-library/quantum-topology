/-
State integrals in one variable: the lines over which they converge absolutely.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Absolute convergence of state integrals in one variable

## Main result

* `FurtherTheorems.StateIntegral.integrable_line_iff`: the integrand of a state integral is integrable
  over a line exactly if its exponent lies between those of the quantum dilogarithm at the two ends.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- A function of one variable is integrable as a function on `ℝ¹`. -/
theorem integrable_unit_iff {f : ℝ → ℂ} :
    Integrable (fun t : Unit → ℝ => f (t ())) ↔ Integrable f :=
  (volume_preserving_funUnique Unit ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding

/-- The integral over a line converges absolutely exactly if the exponent lies between those at the
two ends. -/
theorem integrable_line_iff {A : ℝ} {B : ℕ} {b ω : ℂ} {ε : ℝ} (hb : 0 < b.re)
    (hε : |ε| < width b / 2) :
    (Integrable fun t : ℝ => faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I))) ↔
        A * ε + ω.re ∈ Set.Ioo 0 (B * ε) := by
  have him : ((ε : ℂ) * I).im = ε := by simp
  have hε' : |((ε : ℂ) * I).im| < width b / 2 := by rwa [him]
  have hc : Continuous fun t : ℝ => faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I)) := by
    have := continuous_faddeevPhiC_add hb hε'
    fun_prop
  have e (t : ℝ) : ‖faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I))‖ =
        Real.exp (-(2 * π * ω.im * ε)) *
          (Real.exp (2 * π * (A * ε + ω.re) * t) * ‖faddeevPhiC b (t + ε * I)‖ ^ B) := by
    have h : (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I)).re =
        -(2 * π * ω.im * ε) + 2 * π * (A * ε + ω.re) * t := by
      simp [pow_two]
      ring
    rw [norm_mul, norm_pow, norm_exp, h, Real.exp_add]
    ring
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [e]
  rw [integrable_const_mul_iff (Real.exp_ne_zero _).isUnit,
    integrable_exp_mul_norm_faddeevPhiC_pow_iff hb hε', him]

end FurtherTheorems.StateIntegral

end
