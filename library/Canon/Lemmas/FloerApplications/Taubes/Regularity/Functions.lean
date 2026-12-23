/-
Small functions on a holomorphic curve, and their integrals in a chart.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Functions on a curve

Functions that are small compared with the derivative of a curve are added and multiplied.  The
integral of such a function against a density with compact support in a chart is linear, and there
is a density for which the integral of a given function is not zero.

## Main results

* `FarFloer.Taubes.IsSmallFunction.add`, `sub`, `smul`: sums and multiples of small functions.
* `FarFloer.Taubes.chartPairing_add`, `chartPairing_smul`: the integral is linear.
* `FarFloer.Taubes.exists_chartPairing_ne_zero`: a density with an integral that is not zero.
-/

universe u

open Complex EmbeddedContact Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Pairing

variable {M : Type u} {v : Parametrisation M} {z₀ : v.Domain} {θ : ℂ → ℂ} {f g : v.Domain → ℂ}
  {U : Set v.Domain}

/-- The integrand of the pairing is continuous with compact support. -/
theorem integrable_chartPairing (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U) (hU : IsOpen U)
    (hf : ContinuousOn f U) :
    Integrable fun w => (θ w * f ((chartAt ℂ z₀).symm w)).re := by
  have h1 : Continuous fun w => θ w * f ((chartAt ℂ z₀).symm w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport θ
    · have h2 := hθs hw
      exact hθ.continuousAt.mul (ContinuousAt.comp (hf.continuousAt (hU.mem_nhds h2.2))
        ((chartAt ℂ z₀).continuousAt_symm h2.1))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hw] with w' hw'
      rw [image_eq_zero_of_notMem_tsupport hw', zero_mul]
  exact (continuous_re.comp h1).integrable_of_hasCompactSupport
    ((hθc.mul_right).comp_left zero_re)

theorem chartPairing_add (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    chartPairing z₀ θ (f + g) = chartPairing z₀ θ f + chartPairing z₀ θ g := by
  rw [chartPairing, chartPairing, chartPairing,
    ← integral_add (integrable_chartPairing hθ hθc hθs hU hf)
      (integrable_chartPairing hθ hθc hθs hU hg)]
  simp only [Pi.add_apply, mul_add, add_re]

theorem chartPairing_smul (c : ℝ) : chartPairing z₀ θ (c • f) = c * chartPairing z₀ θ f := by
  rw [chartPairing, chartPairing, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Pi.smul_apply, real_smul]
  rw [mul_left_comm, re_ofReal_mul]

theorem chartPairing_sub (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    chartPairing z₀ θ (f - g) = chartPairing z₀ θ f - chartPairing z₀ θ g := by
  rw [chartPairing, chartPairing, chartPairing,
    ← integral_sub (integrable_chartPairing hθ hθc hθs hU hf)
      (integrable_chartPairing hθ hθc hθs hU hg)]
  simp only [Pi.sub_apply, mul_sub, sub_re]

/-- The pairing depends only on the values in the support of the density. -/
theorem chartPairing_congr
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U) (h : EqOn f g U) :
    chartPairing z₀ θ f = chartPairing z₀ θ g := by
  refine integral_congr_ae (.of_forall fun w => ?_)
  by_cases hw : w ∈ tsupport θ
  · exact congrArg (fun c => (θ w * c).re) (h (hθs hw).2)
  · simp only [image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-- **A function that is not zero has a pairing that is not zero.** -/
theorem exists_chartPairing_ne_zero (hU : IsOpen U) (hz : z₀ ∈ U) (hf : ContinuousOn f U)
    (h0 : f z₀ ≠ 0) : ∃ θ : ℂ → ℂ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U ∧
      chartPairing z₀ θ f ≠ 0 := by
  have h1 : (chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀) = z₀ :=
    (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have h2 : ContinuousAt (fun w => (conj (f z₀) * f ((chartAt ℂ z₀).symm w)).re)
      (chartAt ℂ z₀ z₀) := by
    refine continuous_re.continuousAt.comp (continuousAt_const.mul (ContinuousAt.comp ?_
      ((chartAt ℂ z₀).continuousAt_symm (mem_chart_target ℂ z₀))))
    rw [h1]
    exact hf.continuousAt (hU.mem_nhds hz)
  have h3 : ∀ᶠ w in 𝓝 (chartAt ℂ z₀ z₀), w ∈ (chartAt ℂ z₀).target ∧
      (chartAt ℂ z₀).symm w ∈ U ∧ 0 < (conj (f z₀) * f ((chartAt ℂ z₀).symm w)).re := by
    refine ((chartAt ℂ z₀).open_target.eventually_mem (mem_chart_target ℂ z₀)).and (.and ?_ ?_)
    · refine ((chartAt ℂ z₀).continuousAt_symm (mem_chart_target ℂ z₀)).eventually_mem ?_
      rw [h1]
      exact hU.mem_nhds hz
    · refine h2.eventually_const_lt ?_
      beta_reduce
      rw [h1, ← normSq_eq_conj_mul_self, ofReal_re]
      exact normSq_pos.2 h0
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  let β : ContDiffBump (chartAt ℂ z₀ z₀) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have h5 : tsupport (fun w => conj (f z₀) * (β w : ℂ)) ⊆ Metric.ball (chartAt ℂ z₀ z₀) r :=
    (tsupport_mul_subset_right).trans <| by
      refine (closure_mono (Function.support_comp_subset ofReal_zero β)).trans ?_
      rw [← tsupport, β.tsupport_eq]
      exact Metric.closedBall_subset_ball (show r / 2 < r from half_lt_self hr)
  have h6 : ContDiff ℝ ∞ fun w => conj (f z₀) * (β w : ℂ) :=
    contDiff_const.mul (ofRealCLM.contDiff.comp β.contDiff)
  have h7 : HasCompactSupport fun w => conj (f z₀) * (β w : ℂ) :=
    (β.hasCompactSupport.comp_left ofReal_zero).mul_left
  have h8 : tsupport (fun w => conj (f z₀) * (β w : ℂ)) ⊆
      (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' U :=
    h5.trans fun w hw => ⟨(h4 w hw).1, (h4 w hw).2.1⟩
  refine ⟨_, h6, h7, h8, ?_⟩
  have h9 := integrable_chartPairing h6.continuous h7 h8 hU hf
  have h10 (w : ℂ) : (conj (f z₀) * (β w : ℂ) * f ((chartAt ℂ z₀).symm w)).re =
      β w * (conj (f z₀) * f ((chartAt ℂ z₀).symm w)).re := by
    rw [mul_right_comm, mul_comm _ (β w : ℂ), re_ofReal_mul]
  refine ((integral_pos_iff_support_of_nonneg (fun w => ?_) h9).2 ?_).ne'
  · rw [Pi.zero_apply, h10]
    by_cases hw : w ∈ Metric.ball (chartAt ℂ z₀ z₀) r
    · exact mul_nonneg β.nonneg (h4 w hw).2.2.le
    · rw [β.zero_of_le_dist, zero_mul]
      rw [Metric.mem_ball, not_lt] at hw
      exact (show r / 2 ≤ r from half_le_self hr.le).trans hw
  · refine (Metric.measure_ball_pos volume (chartAt ℂ z₀ z₀)
      (show 0 < r / 3 by positivity)).trans_le (measure_mono fun w hw => ?_)
    rw [Function.mem_support, h10]
    have h11 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    rw [h11, one_mul]
    exact (h4 w (Metric.ball_subset_ball (div_le_self hr.le (by norm_num)) hw)).2.2.ne'

end Pairing

theorem heightWeight_pos {M : Type u} (v : Parametrisation M) (δ : ℝ) (z : v.Domain) :
    0 < heightWeight v δ z :=
  Real.exp_pos _

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {b b' : v.Domain → ℝ} {h h' : v.Domain → ℂ}

namespace IsSmallFunction

theorem mono (hh : IsSmallFunction α J v b h) (hb : ∀ z ∈ immersedPart v, b z ≤ b' z) :
    IsSmallFunction α J v b' h where
  contMDiffOn := hh.contMDiffOn
  norm_le z hz := (hh.norm_le z hz).trans (hb z hz)
  norm_mfderiv_le z a hz := (hh.norm_mfderiv_le z a hz).trans
    (mul_le_mul_of_nonneg_right (hb z hz) (Real.sqrt_nonneg _))

theorem mdifferentiableAt (hh : IsSmallFunction α J v b h) (hv : IsOpen (immersedPart v))
    {z : v.Domain} (hz : z ∈ immersedPart v) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z :=
  (hh.contMDiffOn.contMDiffAt (hv.mem_nhds hz)).mdifferentiableAt (by simp)

theorem smul (hh : IsSmallFunction α J v b h) (hv : IsOpen (immersedPart v)) (c : ℝ) :
    IsSmallFunction α J v (|c| • b) (c • h) where
  contMDiffOn := (c • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn hh.contMDiffOn
  norm_le z hz := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hh.norm_le z hz) (abs_nonneg c)
  norm_mfderiv_le z a hz := by
    have h1 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c • h) z) =
        c • (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) :=
      const_smul_mfderiv (hh.mdifferentiableAt hv hz) c
    rw [h1, smul_apply, norm_smul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.norm_mfderiv_le z a hz) (abs_nonneg c)

theorem add (hh : IsSmallFunction α J v b h) (hh' : IsSmallFunction α J v b' h')
    (hv : IsOpen (immersedPart v)) : IsSmallFunction α J v (b + b') (h + h') where
  contMDiffOn := hh.contMDiffOn.add hh'.contMDiffOn
  norm_le z hz := (norm_add_le _ _).trans (add_le_add (hh.norm_le z hz) (hh'.norm_le z hz))
  norm_mfderiv_le z a hz := by
    have h1 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h + h') z) =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) +
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z) :=
      mfderiv_add (hh.mdifferentiableAt hv hz) (hh'.mdifferentiableAt hv hz)
    rw [h1, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh.norm_mfderiv_le z a hz)
      (hh'.norm_mfderiv_le z a hz))

theorem sub (hh : IsSmallFunction α J v b h) (hh' : IsSmallFunction α J v b' h')
    (hv : IsOpen (immersedPart v)) : IsSmallFunction α J v (b + b') (h - h') := by
  have h1 := hh.add (hh'.smul hv (-1)) hv
  rwa [abs_neg, abs_one, one_smul, neg_one_smul, ← sub_eq_add_neg] at h1

end IsSmallFunction

end FarFloer.Taubes
