/-
The operator `∂̄` on the tautological bundle over the Riemann sphere.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The operator `∂̄` on the tautological bundle

A smooth section of the tautological bundle `O(-1)` over the Riemann sphere is a pair of smooth
functions `s`, `s'` on the plane with `s' z = z⁻¹ s (z⁻¹)` for `z ≠ 0`.  There `∂̄` is bijective: a
holomorphic section vanishes at infinity, and the Cauchy transform solves the equation.

## Main results

* `FurtherProofs.OoguriVafa.existsUnique_dbar_pair`: for each smooth right-hand side the
  equation has exactly one smooth solution.
-/

open Complex Set Filter Topology
open scoped ContDiff ComplexConjugate

namespace FurtherProofs.OoguriVafa

variable {s g g' : ℂ → ℂ} {z : ℂ}

/-- The Cauchy-Riemann operator in the coordinate at infinity. -/
theorem dbar_inv_mul_inv (hz : z ≠ 0) (hs : DifferentiableAt ℝ s z⁻¹) :
    fderiv ℝ (fun w => w⁻¹ * s w⁻¹) z 1 + I * fderiv ℝ (fun w => w⁻¹ * s w⁻¹) z I =
      -(z * conj z ^ 2)⁻¹ * (fderiv ℝ s z⁻¹ 1 + I * fderiv ℝ s z⁻¹ I) := by
  have h1 : HasFDerivAt (fun w : ℂ => w⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.mul' (hs.hasFDerivAt.comp z h1)).fderiv
  have h3 (v : ℂ) : fderiv ℝ s z⁻¹ v = v.re * fderiv ℝ s z⁻¹ 1 + v.im * fderiv ℝ s z⁻¹ I := by
    conv_lhs => rw [← re_add_im v, map_add, ← mul_one (v.re : ℂ), ← real_smul, ← real_smul,
      map_smul, map_smul, real_smul, real_smul]
  have h4 : conj (-(z ^ 2)⁻¹) = ((-(z ^ 2)⁻¹).re : ℂ) - (-(z ^ 2)⁻¹).im * I := by
    conv_lhs => rw [← re_add_im (-(z ^ 2)⁻¹)]
    simp [sub_eq_add_neg]
  have h5 : -(z * conj z ^ 2)⁻¹ = z⁻¹ * conj (-(z ^ 2)⁻¹) := by simp [mul_comm]
  rw [show (fun w => w⁻¹ * s w⁻¹) = (fun w : ℂ => w⁻¹) * s ∘ Inv.inv from rfl, h2, h5, h4]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul, h3 (-(z ^ 2)⁻¹), h3 (I * -(z ^ 2)⁻¹), MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, I_mul_re, I_mul_im, ofReal_neg, Function.comp_apply]
  linear_combination (s z⁻¹ * -(z ^ 2)⁻¹ + z⁻¹ * (-(z ^ 2)⁻¹).im * fderiv ℝ s z⁻¹ I) * I_sq

/-- A solution that decays at infinity is a section. -/
theorem exists_section_of_decay (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ s s' : ℂ → ℂ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ s' ∧ (∀ z ≠ 0, s' z = z⁻¹ * s z⁻¹) ∧
      ∀ z, fderiv ℝ s z 1 + I * fderiv ℝ s z I = g z := by
  obtain ⟨s, hs, hsg, C, hC⟩ := FloerAnalysis.exists_dbar_eq hg hc
  obtain ⟨R, hR, hR'⟩ := hc.isBounded.subset_ball_lt 0 0
  have hg0 (w : ℂ) (hw : R < ‖w‖) : g w = 0 := by
    by_contra h
    have := hR' (subset_tsupport _ h)
    simp only [Metric.mem_ball, dist_zero_right] at this
    exact absurd this (not_lt.2 hw.le)
  let F (w : ℂ) : ℂ := w⁻¹ * s w⁻¹
  have hF (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ F w := by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) w := (contDiffAt_inv ℂ hw).restrict_scalars ℝ
    exact h1.mul (hs.contDiffAt.comp w h1)
  have hd : DifferentiableOn ℂ F (Metric.ball 0 R⁻¹ \ {0}) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.2
    have h1 : R < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hR (norm_pos_iff.2 hw0)]
      simpa using hw.1
    have h2 := dbar_inv_mul_inv hw0 (hs.differentiable (by simp) w⁻¹)
    rw [hsg, hg0 _ h1, mul_zero] at h2
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨(hF w hw0).differentiableAt (by simp), ?_⟩).differentiableWithinAt
    rw [smul_eq_mul]
    linear_combination -I * h2 + fderiv ℝ F w I * I_sq
  have hb : BddAbove (norm ∘ F '' (Metric.ball 0 R⁻¹ \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    refine le_trans ?_ (hC w⁻¹)
    rw [Function.comp_apply, norm_mul, mul_comm]
    gcongr
    linarith [norm_nonneg w⁻¹]
  have hB : Metric.ball (0 : ℂ) R⁻¹ ∈ 𝓝 0 := Metric.ball_mem_nhds _ (inv_pos.2 hR)
  have h := differentiableOn_update_limUnder_of_bddAbove hB hd hb
  refine ⟨s, Function.update F 0 (limUnder (𝓝[≠] 0) F), hs, contDiff_iff_contDiffAt.2 fun w => ?_,
    fun w hw => Function.update_of_ne hw _ _, hsg⟩
  obtain rfl | hw := eq_or_ne w 0
  · exact ((h.analyticAt hB).contDiffAt).restrict_scalars ℝ
  · refine (hF w hw).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy using Function.update_of_ne hy _ _

/-- **The operator `∂̄` on the tautological bundle over the sphere is bijective**: for smooth `g`
and `g'` which are one form with values in the bundle there is exactly one smooth section with this
derivative. -/
theorem existsUnique_dbar_pair (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (h : ∀ z ≠ 0, g' z = -(z⁻¹ * (conj z)⁻¹ ^ 2 * g z⁻¹)) :
    ∃! f : (ℂ → ℂ) × (ℂ → ℂ), (ContDiff ℝ ∞ f.1 ∧ ContDiff ℝ ∞ f.2 ∧
        ∀ z ≠ 0, f.2 z = z⁻¹ * f.1 z⁻¹) ∧
      (∀ z, fderiv ℝ f.1 z 1 + I * fderiv ℝ f.1 z I = g z) ∧
      ∀ z, fderiv ℝ f.2 z 1 + I * fderiv ℝ f.2 z I = g' z := by
  -- the form is split into one with compact support in each chart
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ (z : ℂ) (hz : ‖z‖ ≤ 1) : χ z = 1 := χ.one_of_mem_closedBall (by simpa using hz)
  have hχ' (z : ℂ) (hz : 2 ≤ ‖z‖) : χ z = 0 := χ.zero_of_le_dist (by simpa using hz)
  let g₀ (z : ℂ) : ℂ := χ z * g z
  let g₁ (z : ℂ) : ℂ := if z = 0 then g' 0 else (1 - χ z⁻¹) * g' z
  have h0 : ContDiff ℝ ∞ g₀ := (ofRealCLM.contDiff.comp χ.contDiff).mul hg
  have h0' : HasCompactSupport g₀ :=
    (χ.hasCompactSupport.comp_left (g := ofReal) ofReal_zero).mul_right
  have h1 : ContDiff ℝ ∞ g₁ := contDiff_iff_contDiffAt.2 fun z => by
    obtain rfl | hz := eq_or_ne z 0
    · refine hg'.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (ε := 2⁻¹) (by norm_num)] with z hz
      obtain rfl | hz0 := eq_or_ne z 0
      · simp [g₁]
      · have := hχ' z⁻¹ (by
          rw [norm_inv, le_inv_comm₀ two_pos (norm_pos_iff.2 hz0)]
          simpa using (Metric.mem_ball.1 hz).le)
        simp [g₁, hz0, this]
    · have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z := (contDiffAt_inv ℂ hz).restrict_scalars ℝ
      refine (((contDiffAt_const (c := (1 : ℂ))).sub ((ofRealCLM.contDiff.comp
        χ.contDiff).contDiffAt.comp z h2)).mul hg'.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      simp [g₁, show y ≠ 0 from hy]
  have h1' : HasCompactSupport g₁ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_
    have hz1 : 1 < ‖z‖ := by simpa using hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz1)
    simp [g₁, hz0, hχ z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz1.le)]
  obtain ⟨s, s', hs, hs', hss, hsg⟩ := exists_section_of_decay h0 h0'
  obtain ⟨t', t, ht', ht, htt, htg⟩ := exists_section_of_decay h1 h1'
  have hD {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) : DifferentiableAt ℝ f z :=
    hf.differentiable (by simp) z
  have hc {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
      Continuous fun z => fderiv ℝ f z 1 + I * fderiv ℝ f z I := by
    have := hf.continuous_fderiv (by simp)
    fun_prop
  have hext {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) (h : ∀ z ≠ 0, F z = G z) :
      F = G := hF.ext_on (dense_compl_singleton 0) hG h
  -- the equation at infinity
  have hinf {f f' : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
      (hff : ∀ z ≠ 0, f' z = z⁻¹ * f z⁻¹) (z : ℂ) (hz : z ≠ 0) :
      fderiv ℝ f' z 1 + I * fderiv ℝ f' z I =
        -(z * conj z ^ 2)⁻¹ * (fderiv ℝ f z⁻¹ 1 + I * fderiv ℝ f z⁻¹ I) := by
    have : f' =ᶠ[𝓝 z] fun w => w⁻¹ * f w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy using hff y hy
    rw [this.fderiv_eq, dbar_inv_mul_inv hz (hD hf _)]
  have hsum : ContDiff ℝ ∞ (s + t) := hs.add ht
  have hsum' : ContDiff ℝ ∞ (s' + t') := hs'.add ht'
  have hff (z : ℂ) (hz : z ≠ 0) : (s' + t') z = z⁻¹ * (s + t) z⁻¹ := by
    simp only [Pi.add_apply, hss z hz, htt z⁻¹ (inv_ne_zero hz), inv_inv]
    field_simp
  have e1 : (fun z => fderiv ℝ (s + t) z 1 + I * fderiv ℝ (s + t) z I) = g := by
    refine hext (hc hsum) hg.continuous fun z hz => ?_
    have h2 := hinf ht' ht htt z hz
    have hcz : conj z ≠ 0 := by simpa using hz
    rw [htg, show g₁ z⁻¹ = (1 - χ z) * g' z⁻¹ by simp [g₁, hz], h _ (inv_ne_zero hz)] at h2
    rw [fderiv_add (hD hs z) (hD ht z), add_apply, add_apply]
    have h3 := hsg z
    simp only [inv_inv, map_inv₀] at h2
    have h4 : -(z * conj z ^ 2)⁻¹ * ((1 - χ z) * -(z * conj z ^ 2 * g z)) = (1 - χ z) * g z := by
      field_simp
    rw [h4] at h2
    linear_combination h3 + h2
  have e2 : (fun z => fderiv ℝ (s' + t') z 1 + I * fderiv ℝ (s' + t') z I) = g' := by
    refine hext (hc hsum') hg'.continuous fun z hz => ?_
    rw [hinf hsum hsum' hff z hz, congrFun e1, h z hz]
    simp only [mul_inv, inv_pow]
    ring
  refine ⟨(s + t, s' + t'), ⟨⟨hsum, hsum', hff⟩, congrFun e1, congrFun e2⟩, ?_⟩
  rintro ⟨f, f'⟩ ⟨⟨hf, hf', hfr⟩, hfg, -⟩
  dsimp only at hf hf' hfr hfg
  -- the difference of two solutions is holomorphic and vanishes at infinity
  have e3 : f = s + t := by
    have h2 : Differentiable ℂ (f - (s + t)) := fun z => by
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨(hD hf z).sub (hD hsum z), ?_⟩
      rw [fderiv_sub (hD hf z) (hD hsum z), sub_apply, sub_apply, smul_eq_mul]
      linear_combination -I * (hfg z) + I * (congrFun e1 z) +
        (fderiv ℝ f z I - fderiv ℝ (s + t) z I) * I_sq
    have h3 : Tendsto (fun z : ℂ => z⁻¹ * (f' - (s' + t')) z⁻¹) (cocompact ℂ) (𝓝 0) := by
      have h4 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv₀_cobounded.comp
        (Metric.cobounded_eq_cocompact (α := ℂ)).ge
      have h5 := (hf'.continuous.sub hsum'.continuous).tendsto 0
      simpa using h4.mul (h5.comp h4)
    have h6 : Tendsto (f - (s + t)) (cocompact ℂ) (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      have hz : z ≠ 0 := hz
      simp only [Pi.sub_apply, hfr _ (inv_ne_zero hz), hff _ (inv_ne_zero hz), inv_inv]
      field_simp
    exact sub_eq_zero.1 (funext (h2.apply_eq_of_tendsto_cocompact · h6))
  refine Prod.ext e3 (hext hf'.continuous hsum'.continuous fun z hz => ?_)
  exact (hfr z hz).trans (e3 ▸ (hff z hz).symm)

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
