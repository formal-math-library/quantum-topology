import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean value property in several variables

The value of a holomorphic function at the centre of a ball is its mean over the ball, for every
norm on a complex vector space of finite dimension and every Haar measure. So the square of the
function at the centre is at most the mean square.

## Main results

* `FurtherTheory.Faithful.setIntegral_ball_eq`: the mean value property.
* `FurtherTheory.Faithful.measureReal_ball_mul_norm_sq_le`: the inequality for the square.
-/

open MeasureTheory Metric Set
open scoped Real

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Multiplication with a complex number of norm one preserves the Haar measures. -/
theorem measurePreserving_smul_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun y : E => a • y) μ μ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  set f : E →ₗ[ℝ] E := (LinearMap.lsmul ℂ E a).restrictScalars ℝ with hf
  have hdet : LinearMap.det f ≠ 0 := by
    refine (LinearMap.isUnit_det f ?_).ne_zero
    refine (Module.End.isUnit_iff f).2 ⟨smul_right_injective E ha0, fun y => ⟨a⁻¹ • y, ?_⟩⟩
    simp [hf, smul_smul, ha0]
  have hmeas : Measurable f := (continuous_const_smul a).measurable
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have h2 := congrArg (fun ν : Measure E => ν (ball 0 1)) h1
  have h3 : f ⁻¹' ball 0 1 = ball 0 1 := by
    ext y
    simp [hf, norm_smul, ha]
  simp only [Measure.map_apply hmeas measurableSet_ball, h3, Measure.smul_apply, smul_eq_mul] at h2
  have h4 : ENNReal.ofReal |(LinearMap.det f)⁻¹| = 1 :=
    ((ENNReal.mul_left_inj (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne).1
      ((one_mul _).trans h2)).symm
  rw [h4, one_smul] at h1
  exact ⟨hmeas, h1⟩

/-- The **mean value property**: the integral of a holomorphic function over a ball is the value at
the centre times the volume. -/
theorem setIntegral_ball_eq {v : E → ℂ} {z : E} {ρ : ℝ} {U : Set E} (hU : IsOpen U)
    (hz : closedBall z ρ ⊆ U) (hv : DifferentiableOn ℂ v U) :
    ∫ y in ball z ρ, v y ∂μ = μ.real (ball z ρ) * v z := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hUb : ∀ y ∈ closedBall (0 : E) ρ, ∀ a : ℂ, ‖a‖ ≤ 1 → z + a • y ∈ U := fun y hy a ha => by
    refine hz ?_
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg y) ha).trans hy
  -- the mean over the circle through a point
  have h1 : ∀ y ∈ ball (0 : E) ρ, ∫ θ in (0)..2 * π, v (z + circleMap 0 1 θ • y) = 2 * π * v z :=
    fun y hy => by
      have hd : DifferentiableOn ℂ (fun a : ℂ => v (z + a • y)) (closedBall 0 1) := fun a ha => by
        have hm := hUb y (ball_subset_closedBall hy) a (by simpa using ha)
        have h : DifferentiableAt ℂ (fun a : ℂ => v (z + a • y)) a :=
          (hv.differentiableAt (hU.mem_nhds hm)).comp a (by fun_prop)
        exact h.differentiableWithinAt
      have h : DiffContOnCl ℂ (fun a : ℂ => v (z + a • y)) (ball 0 |1|) :=
        hd.diffContOnCl_ball (by simp)
      have h2 := h.circleAverage
      rw [Real.circleAverage_def, zero_smul, add_zero, inv_smul_eq_iff₀ (by positivity)] at h2
      rw [h2, Complex.real_smul]
      push_cast
      ring
  -- the integral over the ball does not change under rotations
  have h2 : ∀ θ : ℝ, ∫ y in ball (0 : E) ρ, v (z + circleMap 0 1 θ • y) ∂μ =
      ∫ y in ball z ρ, v y ∂μ := fun θ => by
    have ha : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hemb : MeasurableEmbedding fun y : E => z + circleMap 0 1 θ • y :=
      ((Homeomorph.smulOfNeZero _ (norm_ne_zero_iff.1 (by simp))).trans
        (Homeomorph.addLeft z)).measurableEmbedding
    have hpre : (fun y : E => z + circleMap 0 1 θ • y) ⁻¹' ball z ρ = ball 0 ρ := by
      ext y
      simp [norm_smul]
    rw [← hpre]
    exact ((measurePreserving_add_left μ z).comp
      (measurePreserving_smul_of_norm_eq_one μ ha)).setIntegral_preimage_emb hemb v _
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (y : E) => v (z + circleMap 0 1 θ • y))
      ((volume.restrict (uIoc 0 (2 * π))).prod (μ.restrict (ball 0 ρ))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry fun (θ : ℝ) (y : E) => v (z + circleMap 0 1 θ • y))
        (uIcc 0 (2 * π) ×ˢ closedBall 0 ρ) := by
      refine hv.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
      exact hUb _ hp.2 _ (by simp)
    have hK : IsCompact (uIcc 0 (2 * π) ×ˢ closedBall (0 : E) ρ) :=
      isCompact_uIcc.prod (isCompact_closedBall 0 ρ)
    exact (hc.integrableOn_compact hK).mono_set
      (prod_mono uIoc_subset_uIcc ball_subset_closedBall)
  have h3 := intervalIntegral_integral_swap hint
  simp only [h2] at h3
  rw [intervalIntegral.integral_const, setIntegral_congr_fun measurableSet_ball h1,
    setIntegral_const, sub_zero, Complex.real_smul, Complex.real_smul] at h3
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hr : μ.real (ball (0 : E) ρ) = μ.real (ball z ρ) :=
    congrArg ENNReal.toReal (Measure.addHaar_ball_center μ z ρ).symm
  rw [hr] at h3
  push_cast at h3
  exact mul_left_cancel₀ hπ (h3.trans (by ring))

/-- The square of a holomorphic function at a point is at most its mean over a ball. -/
theorem measureReal_ball_mul_norm_sq_le {v : E → ℂ} {z : E} {ρ : ℝ} {U : Set E} (hU : IsOpen U)
    (hz : closedBall z ρ ⊆ U) (hv : DifferentiableOn ℂ v U) :
    μ.real (ball z ρ) * ‖v z‖ ^ 2 ≤ ∫ y in ball z ρ, ‖v y‖ ^ 2 ∂μ := by
  have h := setIntegral_ball_eq μ hU hz (hv.pow 2)
  have h1 := norm_integral_le_integral_norm (μ := μ.restrict (ball z ρ)) fun y => v y ^ 2
  have h2 : ‖∫ y in ball z ρ, v y ^ 2 ∂μ‖ = μ.real (ball z ρ) * ‖v z‖ ^ 2 :=
    (congrArg norm h).trans (by simp)
  simpa only [h2, norm_pow] using h1

end FurtherTheory.Faithful
