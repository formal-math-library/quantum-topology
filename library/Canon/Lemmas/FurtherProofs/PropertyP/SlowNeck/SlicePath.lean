/-
Paths of functions on a compact space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Paths of functions on a compact space

A function of the time and of a point of a compact space which is continuously differentiable in the
time is a differentiable path of square integrable functions.  If a path `u` in a Hilbert space
vanishes for large times, a lower bound for `⟪z - u', U u⟫` with a symmetric operator `U` is one for
the norm of `z`.

## Main results

* `FurtherProofs.PropertyP.hasDerivAt_slicePath`: the derivative of the path.
* `FurtherProofs.PropertyP.integral_norm_sq_le_of_symmetric`: the lower bound.
-/

open scoped RealInnerProductSpace ENNReal Topology
open MeasureTheory Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N] [CompactSpace N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CompactSpace N] [NormedSpace ℝ V] in
/-- The function `v` at the time `t`. -/
def slicePath (v : C(ℝ × N, V)) (t : ℝ) : C(N, V) := v.curry t

omit [CompactSpace N] [NormedSpace ℝ V] in
@[simp]
theorem slicePath_apply (v : C(ℝ × N, V)) (t : ℝ) (y : N) : slicePath v t y = v (t, y) := rfl

omit [CompactSpace N] [NormedSpace ℝ V] in
theorem continuous_slicePath (v : C(ℝ × N, V)) : Continuous (slicePath v) := v.curry.continuous

/-- **The derivative of a path of functions.** -/
theorem hasDerivAt_slicePath [CompleteSpace V] {v v' : C(ℝ × N, V)}
    (h : ∀ t y, HasDerivAt (fun s => v (s, y)) (v' (t, y)) t) (t : ℝ) :
    HasDerivAt (slicePath v) (slicePath v' t) t := by
  have hc := continuous_slicePath v'
  have h1 : slicePath v = fun s => slicePath v t + ∫ r in t..s, slicePath v' r := by
    funext s
    ext y
    have h2 := (ContinuousMap.evalCLM ℝ y : C(N, V) →L[ℝ] V).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) t s)
    have h3 : (∫ r in t..s, slicePath v' r) y = ∫ r in t..s, v' (r, y) := h2.symm
    rw [ContinuousMap.add_apply, h3, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => h r y) ((v'.continuous.comp (by fun_prop)).intervalIntegrable t s)]
    simp
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {U : 𝓗 →L[ℝ] 𝓗}

/-- **A lower bound from a symmetric operator.** -/
theorem integral_norm_sq_le_of_symmetric (hU : ∀ v w, ⟪U v, w⟫ = ⟪v, U w⟫) {u u' : ℝ → 𝓗}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u') (hc : HasCompactSupport u) {c σ : ℝ}
    (hc0 : 0 < c) {m : ℝ → ℝ} (hm : Integrable fun t => m t ^ 2)
    (h : ∀ᵐ t, c * ‖u t‖ ^ 2 ≤ m t * ‖u t‖ + σ * ⟪u' t, U (u t)⟫) :
    c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤ ∫ t, m t ^ 2 := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hi : Integrable fun t => ‖u t‖ ^ 2 :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun t ht h0 => ht (by simp [h0]))
  have hd : ∀ t, HasDerivAt (fun t => ⟪u t, U (u t)⟫) (2 * ⟪u' t, U (u t)⟫) t := fun t => by
    refine ((hu t).inner ℝ (U.hasFDerivAt.comp_hasDerivAt t (hu t))).congr_deriv ?_
    rw [← hU, real_inner_comm]
    exact (two_mul _).symm
  have hi' : Integrable fun t => 2 * ⟪u' t, U (u t)⟫ :=
    (continuous_const.mul (hu'.inner (U.continuous.comp hcont))).integrable_of_hasCompactSupport
      (hc.mono fun t ht h0 => ht (by simp [h0]))
  have hi₀ : Integrable fun t => ⟪u t, U (u t)⟫ :=
    (hcont.inner (U.continuous.comp hcont)).integrable_of_hasCompactSupport
      (hc.mono fun t ht h0 => ht (by simp [h0]))
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hi' hi₀
  have h1 : ∫ t, c ^ 2 * ‖u t‖ ^ 2 ≤ ∫ t, (m t ^ 2 + c * σ * (2 * ⟪u' t, U (u t)⟫)) := by
    refine integral_mono_ae (hi.const_mul _) (hm.add (hi'.const_mul _)) ?_
    filter_upwards [h] with t ht
    nlinarith [sq_nonneg (m t - c * ‖u t‖), mul_le_mul_of_nonneg_left ht hc0.le]
  rwa [integral_const_mul, integral_add hm (hi'.const_mul _), integral_const_mul, h0, mul_zero,
    add_zero] at h1

end FurtherProofs.PropertyP
