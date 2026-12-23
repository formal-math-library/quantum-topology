/-
Limits of functions whose derivatives vanish in the limit.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Constant limits

If the derivatives of functions on a convex set tend to zero in mean square, and the functions
converge locally uniformly, then the limit is constant.

## Main results

* `FurtherProofs.PropertyP.eq_of_tendsto_eLpNorm_fderiv`
-/

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal ContDiff

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Limits of functions whose derivatives tend to zero in mean square are constant.** -/
theorem eq_of_tendsto_eLpNorm_fderiv {κ : Type*} {l : Filter κ} [l.NeBot] {V U : Set E}
    (hV : IsOpen V) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hUV : closure U ⊆ V) {γ : κ → E → F} {γ₀ : E → F} (hγ : ∀ᶠ n in l, ContDiffOn ℝ 1 (γ n) V)
    (h0 : Tendsto (fun n => eLpNorm (fderiv ℝ (γ n)) 2 (μ.restrict U)) l (𝓝 0))
    (hlim : TendstoLocallyUniformlyOn γ γ₀ l U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    γ₀ x = γ₀ y := by
  have hint : ∀ {W : Type} [NormedAddCommGroup W] {f : E → W}, ContinuousOn f V →
      ∫⁻ z in U, ‖f z‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ z in U, ‖f z‖ ^ 2 ∂μ) := fun {W} _ f hf => by
    have h1 : IntegrableOn (fun z => ‖f z‖ ^ 2) U μ :=
      (((hf.mono hUV).norm.pow 2).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set C := diam U ^ 2 * 2 ^ finrank ℝ E
  have h1 : ∀ᶠ n in l, ∃ c : F, ∫⁻ z in U, ‖γ n z - c‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal C * eLpNorm (fderiv ℝ (γ n)) 2 (μ.restrict U) ^ 2 := by
    filter_upwards [hγ] with n hn
    obtain ⟨c, hc⟩ := AveragedPoincare.exists_constant μ hV hU ⟨x, hx⟩ hb hUc hUV
      (fun a ha z hz => dist_eq_norm z a ▸ dist_le_diam_of_mem hb hz ha) hn
    have h2 := eLpNorm_pow_eq_lintegral (fderiv ℝ (γ n)) (μ.restrict U) 2
    rw [Nat.cast_ofNat] at h2
    refine ⟨c, ?_⟩
    rw [h2, hint (f := fun z => γ n z - c) (hn.continuousOn.sub continuousOn_const),
      hint (hn.continuousOn_fderiv_of_isOpen hV le_rfl), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hc
  obtain ⟨c, hc⟩ := h1.choice
  have key : ∀ z ∈ U, Tendsto c l (𝓝 (γ₀ z)) := fun z hz => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hcont : ContinuousAt γ₀ z := (hlim.continuousOn (hγ.mono fun n hn =>
      hn.continuousOn.mono (subset_closure.trans hUV)).frequently).continuousAt (hU.mem_nhds hz)
    obtain ⟨t, ht, hγt⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim (ε / 3) (by positivity) z hz
    rw [hU.nhdsWithin_eq hz] at ht
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht (hU.mem_nhds hz))
      (Metric.continuousAt_iff'.1 hcont (ε / 3) (by positivity)))
    have hμ : ENNReal.ofReal (ε / 3) ^ 2 * μ (ball z r) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by simpa using hε)) (measure_ball_pos μ z hr).ne'
    have h2 : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fderiv ℝ (γ n)) 2 (μ.restrict U) ^ 2) l
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow 2).tendsto 0).comp h0)
        (.inr ENNReal.ofReal_ne_top)
    filter_upwards [hc, hγt, h2.eventually_lt_const (pos_iff_ne_zero.2 hμ)] with n hn hnt hlt
    by_contra! hcε
    refine (hn.trans_lt hlt).not_ge ?_
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_ball fun w hw => ?_).trans
      (lintegral_mono_set fun w hw => (hball hw).1.2)
    gcongr
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := hnt w (hball hw).1.1
    have h4 : dist (γ₀ w) (γ₀ z) < ε / 3 := (hball hw).2
    have h5 := dist_triangle4 (c n) (γ n w) (γ₀ w) (γ₀ z)
    rw [dist_comm (γ₀ w)] at h3
    rw [dist_comm (c n) (γ n w), dist_eq_norm (γ n w) (c n)] at h5
    linarith
  exact tendsto_nhds_unique (key x hx) (key y hy)

end FurtherProofs.PropertyP
