import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.AndersenKashaev.Parameter
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion

/-!
# Uniqueness of Laplace transforms near the origin

A continuous function with exponential decay on a finite-dimensional inner product space vanishes
if its two-sided Laplace transform vanishes at all small real arguments: along each line the
transform is holomorphic in a strip, so the Fourier transform vanishes.

## Main results

* `FurtherProofs.HTriangulationLimit.eq_zero_of_laplace_eq_zero`
-/

noncomputable section

open Complex MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace Topology

namespace FurtherProofs.HTriangulationLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {f : V → ℂ} {K κ δ : ℝ}

/-- **Uniqueness of Laplace transforms**: a continuous function with exponential decay is zero if
its Laplace transform is zero near the origin. -/
theorem eq_zero_of_laplace_eq_zero (hf : Continuous f) (hκ : 0 < κ)
    (hle : ∀ x, ‖f x‖ ≤ K * Real.exp (-κ * ‖x‖)) (hδ : 0 < δ)
    (h : ∀ ξ : V, ‖ξ‖ < δ → ∫ x, exp (⟪ξ, x⟫ : ℝ) * f x = 0) : f = 0 := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hle 0)
    simpa using this
  have key : 𝓕 f = 0 := by
    funext ξ
    set r : ℝ := κ / (2 * (‖ξ‖ + 1)) with hr
    have hξ : 0 < ‖ξ‖ + 1 := by positivity
    have hr0 : 0 < r := by positivity
    set S : Set ℂ := {z | |z.re| < r} with hS
    set g : ℂ → ℂ := fun z => ∫ x, exp (z * (⟪ξ, x⟫ : ℝ)) * f x with hg
    have hSo : IsOpen S := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
    have hSc : Convex ℝ S := by
      have : S = {w : ℂ | -r < w.re} ∩ {w | w.re < r} := by
        ext w
        simp [hS, abs_lt]
      rw [this]
      exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
    have hbound : ∀ z ∈ S, ∀ x, ‖exp (z * (⟪ξ, x⟫ : ℝ)) * f x‖ ≤
        K * Real.exp (-(κ / 2) * ‖x‖) := fun z hz x => by
      rw [norm_mul, norm_exp, re_mul_ofReal]
      refine (mul_le_mul_of_nonneg_left (hle x) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
      have h1 : z.re * ⟪ξ, x⟫ ≤ r * (‖ξ‖ * ‖x‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (le_of_lt hz) (abs_real_inner_le_norm ξ x) (abs_nonneg _) hr0.le
      have h2 : r * (‖ξ‖ + 1) = κ / 2 := by
        rw [hr]
        field_simp
      nlinarith [norm_nonneg x, mul_nonneg hr0.le (norm_nonneg x)]
    have hint : Integrable (fun x : V => K * Real.exp (-(κ / 2) * ‖x‖)) :=
      (AndersenKashaev.integrable_exp_neg_mul_norm volume (half_pos hκ)).const_mul K
    have hd : DifferentiableOn ℂ g S := fun z hz => by
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hSo z hz
      refine (AndersenKashaev.differentiableAt_integral_of_dominated hρ (fun w _ => ?_) hint
        fun x w hw => ⟨?_, hbound w (hball hw) x⟩).differentiableWithinAt
      · exact (by fun_prop : Continuous fun x : V =>
          exp (w * (⟪ξ, x⟫ : ℝ)) * f x).aestronglyMeasurable
      · fun_prop
    have hz : Set.EqOn g 0 S := by
      refine (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero
        hSc.isPreconnected (z₀ := 0) (by simpa [hS] using hr0) ?_
      have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
            simpa using (ne_of_gt (show (0 : ℝ) < t from ht))⟩
      refine ht.frequently (Filter.Eventually.frequently ?_)
      have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ / (‖ξ‖ + 1) :=
        (eventually_lt_nhds (div_pos hδ hξ)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hlt, eventually_mem_nhdsWithin] with t ht ht0
      have ht0 : 0 < t := ht0
      have := h (t • ξ) (by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        rw [lt_div_iff₀ hξ] at ht
        nlinarith)
      simpa [hg, inner_smul_left] using this
    have h0 := hz (x := -(2 * π * I)) (by simpa [hS] using hr0)
    rw [Real.fourier_eq', Pi.zero_apply]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h0
    simp only [smul_eq_mul, real_inner_comm]
    congr 2
    push_cast
    ring
  have hfi : Integrable f := AndersenKashaev.integrable_of_norm_le_exp volume hf hκ hle
  have := hf.fourierInv_fourier_eq hfi (by rw [key]; exact integrable_zero _ _ _)
  rw [← this, key]
  funext x
  simp [Real.fourierInv_eq]

end FurtherProofs.HTriangulationLimit

end
