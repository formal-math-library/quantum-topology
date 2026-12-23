/-
Functions of the plane near infinity.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Functions of the plane near infinity

## Main results

* `FurtherNotions.not_tendsto_cobounded_zero`: a function of norm at least one near infinity does not
  tend to zero there.
* `FurtherNotions.meromorphicOn_charts`: a function that is meromorphic on the plane and at infinity is
  so in both charts of the projective line.
* `FurtherNotions.not_meromorphicAt_exp_inv`: the exponential function is not meromorphic at infinity.
-/

namespace FurtherNotions

open Filter
open scoped Topology

/-- A function of norm at least one near infinity does not tend to zero there. -/
theorem not_tendsto_cobounded_zero {f : ℂ → ℂ} (r : ℝ) (h : ∀ s, r ≤ ‖s‖ → 1 ≤ ‖f s‖) :
    ¬ Tendsto f (Bornology.cobounded ℂ) (𝓝 0) := fun hf => by
  obtain ⟨s, h1, h2⟩ := (((tendsto_zero_iff_norm_tendsto_zero.1 hf).eventually_lt_const
    one_pos).and (eventually_cobounded_le_norm r)).exists
  exact absurd h1 (not_lt.2 (h s h2))

/-- The function `2 s³`. -/
theorem not_tendsto_two_mul_cube :
    ¬ Tendsto (fun s : ℂ => s ^ 2 * (2 * s)) (Bornology.cobounded ℂ) (𝓝 0) :=
  not_tendsto_cobounded_zero 1 fun s hs => by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_two]
    nlinarith [one_le_pow₀ hs (n := 2)]

/-- A function that is meromorphic on the plane and at infinity is so in both charts of the
projective line. -/
theorem meromorphicOn_charts {f : ℂ → ℂ} (h : Meromorphic f)
    (h' : MeromorphicAt (fun w => f w⁻¹) 0) :
    RiemannSurface.MeromorphicOn f Set.univ ∧
      RiemannSurface.MeromorphicOn (fun w => f w⁻¹) Set.univ := by
  refine ⟨fun a _ => h a, fun a _ => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact h'
  · exact (h a⁻¹).comp_analyticAt (analyticAt_inv ha)

/-- The exponential function is not meromorphic at infinity. -/
theorem not_meromorphicAt_exp_inv : ¬ MeromorphicAt (fun w => Complex.exp w⁻¹) 0 := fun h => by
  have hn (t : ℝ) : ‖Complex.exp (t : ℂ)⁻¹‖ = Real.exp t⁻¹ := by
    rw [Complex.norm_exp, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hc {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
      Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[s] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
        simpa using fun e : t = 0 => hs (e ▸ ht)⟩
  rcases lt_or_ge (meromorphicOrderAt (fun w => Complex.exp w⁻¹) 0) 0 with ho | ho
  · have h1 := tendsto_norm_cobounded_atTop.comp
      ((tendsto_cobounded_of_meromorphicOrderAt_neg ho).comp (hc (s := Set.Iio 0) (by simp)))
    refine not_tendsto_nhds_of_tendsto_atTop h1 0 ?_
    simpa [Function.comp_def, hn] using Real.tendsto_exp_atBot.comp tendsto_inv_nhdsLT_zero
  · obtain ⟨c, h1⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h ho
    refine not_tendsto_nhds_of_tendsto_atTop ?_ ‖c‖ (h1.comp (hc (s := Set.Ioi 0) (by simp))).norm
    simpa [Function.comp_def, hn] using Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero

end FurtherNotions
