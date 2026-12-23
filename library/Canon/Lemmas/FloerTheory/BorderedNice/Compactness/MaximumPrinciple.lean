/-
Maximum principles for almost holomorphic maps to the strip.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Planar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Maximum principles

Let `f` be almost holomorphic on an open preconnected set.  The real part has no maximum inside.
If its real part lies in `[0, 1]` and a level set of the imaginary part meets the boundary only
where the real part is `0` or `1`, then the imaginary part stays below that level: both follow by
integrating the Jacobian against a cut-off.

## Main results

* `FloerTheory.BorderedNice.re_le_of_compact`: the real part.
* `FloerTheory.BorderedNice.im_le_of_compact`: the imaginary part.
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace FloerTheory.BorderedNice

/-- A continuous non-negative function that vanishes off a compact set and integrates to zero over
an open set is zero there. -/
theorem eq_zero_of_setIntegral_eq_zero {Ω K : Set ℂ} {h : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : ContinuousOn h Ω) (h0 : ∀ z ∈ Ω, 0 ≤ h z)
    (hout : ∀ z ∈ Ω, z ∉ K → h z = 0) (hint : ∫ z in Ω, h z = 0) {z : ℂ} (hz : z ∈ Ω) :
    h z = 0 := by
  have hi : IntegrableOn h Ω :=
    ((hc.mono hKΩ).integrableOn_compact hK).of_forall_sdiff_eq_zero hΩ.measurableSet
      fun w hw => hout w hw.1 hw.2
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall h0)) hi).1 hint
  exact Measure.eqOn_open_of_ae_eq hae hΩ hc continuousOn_const hz

/-- A function whose differential vanishes above a level, and that goes below every higher level,
stays below that level. -/
theorem le_of_fderiv_eq_zero {Ω : Set ℂ} {g : ℂ → ℝ} {M : ℝ} (hΩ : IsOpen Ω)
    (hΩ' : IsPreconnected Ω) (hg : DifferentiableOn ℝ g Ω)
    (hd : ∀ z ∈ Ω, M < g z → fderiv ℝ g z = 0) (hlow : ∀ M' > M, ∃ z ∈ Ω, g z < M')
    {z : ℂ} (hz : z ∈ Ω) : g z ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨w, hw, hwz⟩ := hlow _ hlt
  have hopen : ∀ y ∈ Ω, g y = g z → ∀ᶠ y' in 𝓝 y, g y' = g z := fun y hy he => by
    have hev : ∀ᶠ y' in 𝓝 y, y' ∈ Ω ∧ M < g y' := (eventually_mem_set.2 (hΩ.mem_nhds hy)).and
      ((hg.continuousOn.continuousAt (hΩ.mem_nhds hy)).eventually (eventually_gt_nhds (he ▸ hlt)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine eventually_of_mem (Metric.ball_mem_nhds y hr) fun y' hy' => ?_
    rw [← he]
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y r).isPreconnected
      (hg.mono fun v hv => (hball v hv).1) (fun v hv => hd v (hball v hv).1 (hball v hv).2) hy'
      (Metric.mem_ball_self hr)
  have hsub : Ω ⊆ {y | ∀ᶠ y' in 𝓝 y, g y' = g z} := by
    refine hΩ'.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z, hz, hopen z hz rfl⟩
      fun y hy => hopen y hy.2 ?_
    by_contra hne
    obtain ⟨y', h1, h2⟩ := mem_closure_iff_nhds.1 hy.1 _
      ((hg.continuousOn.continuousAt (hΩ.mem_nhds hy.2)).eventually_ne hne)
    exact h1 (mem_of_mem_nhds h2 :)
  exact hwz.ne (hsub hw).self_of_nhds

variable {Ω : Set ℂ} {f : ℂ → ℂ}

/-- The differential of the real part. -/
theorem fderiv_re_apply {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re := by
  rw [show (fun w => (f w).re) = Complex.reCLM ∘ f from rfl,
    (Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

/-- The differential of the imaginary part. -/
theorem fderiv_im_apply {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  rw [show (fun w => (f w).im) = Complex.imCLM ∘ f from rfl,
    (Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

/-- The Jacobian is continuous. -/
theorem continuousOn_jacobian (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (fun z => jacobian (fderiv ℝ f z)) Ω := by
  have h := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hv : ∀ v : ℂ, ContinuousOn (fun z => fderiv ℝ f z v) Ω :=
    fun v => h.clm_apply continuousOn_const
  exact ((Complex.continuous_re.comp_continuousOn (hv 1)).mul
    (Complex.continuous_im.comp_continuousOn (hv Complex.I))).sub
    ((Complex.continuous_re.comp_continuousOn (hv Complex.I)).mul
      (Complex.continuous_im.comp_continuousOn (hv 1)))

/-- **The test against a weight.**  The derivative of the cut-off of an affine function of the
real part against the Jacobian, plus the cut-off against the differential of the weight wedged with
that of the imaginary part, integrates to zero. -/
theorem setIntegral_ramp_eq_zero (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {w : ℂ → ℝ}
    (hw : ContDiffOn ℝ 1 w Ω) {ε s c : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hsub : ∀ z ∈ Ω, w z ≠ 0 → ε < s * ((f z).re - c) → z ∈ K) :
    ∫ z in Ω, (s * softRampDeriv ε (s * ((f z).re - c)) * w z * jacobian (fderiv ℝ f z) +
      softRamp ε (s * ((f z).re - c)) * (fderiv ℝ w z 1 * (fderiv ℝ f z Complex.I).im -
        fderiv ℝ w z Complex.I * (fderiv ℝ f z 1).im)) = 0 := by
  set u : ℂ → ℝ := fun z => s * ((f z).re - c)
  have hre : ContDiffOn ℝ 2 (fun z => (f z).re) Ω := Complex.reCLM.contDiff.comp_contDiffOn hf
  have him : ContDiffOn ℝ 2 (fun z => (f z).im) Ω := Complex.imCLM.contDiff.comp_contDiffOn hf
  have hu : ContDiffOn ℝ 1 (fun z => softRamp ε (u z)) Ω :=
    (contDiff_softRamp hε).comp_contDiffOn
      (contDiffOn_const.mul ((hre.of_le one_le_two).sub contDiffOn_const))
  refine (setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_).trans
    (setIntegral_wedge_eq_zero hΩ hK hKΩ (F := fun z => w z * softRamp ε (u z))
      (hw.mul hu) (fun z hz hzK => ?_) him)
  · have hd : DifferentiableAt ℝ f z :=
      (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
    have hud : HasFDerivAt u (s • (Complex.reCLM.comp (fderiv ℝ f z))) z :=
      ((Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).sub_const c).const_mul s
    have hwd := (hw.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
    have hr : HasFDerivAt (fun v => softRamp ε (u v))
        (softRampDeriv ε (u z) • s • Complex.reCLM.comp (fderiv ℝ f z)) z :=
      (hasDerivAt_softRamp hε (u z)).comp_hasFDerivAt z hud
    rw [(hwd.hasFDerivAt.fun_mul hr).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      smul_eq_mul, fderiv_im_apply hd, jacobian, u]
    ring
  · by_contra h0
    obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul h0
    exact hzK (hsub z hz h1 (not_le.1 fun hle => h2 (softRamp_eq_zero hle)))

variable (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω) (hf : ContDiffOn ℝ 2 f Ω)
  (hA : ∀ z ∈ Ω, ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤
    1 / 4 * ‖fderiv ℝ f z 1‖)
include hΩ hΩ' hf hA

/-- **The real part.**  Signed by `s`, it stays below `M` if it goes below every higher level and
its sets above them lie in compact subsets. -/
theorem re_le_of_compact {s M : ℝ} (hs : s = 1 ∨ s = -1)
    (hlow : ∀ M' > M, ∃ z ∈ Ω, s * (f z).re < M')
    (hcpt : ∀ M' > M, ∃ K ⊆ Ω, IsCompact K ∧ ∀ z ∈ Ω, M' < s * (f z).re → z ∈ K)
    {z : ℂ} (hz : z ∈ Ω) : s * (f z).re ≤ M := by
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have hd : ∀ z ∈ Ω, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
  refine le_of_fderiv_eq_zero (g := fun z => s * (f z).re) hΩ hΩ'
    (fun y hy => ((Complex.reCLM.differentiableAt.comp y (hd y hy)).const_mul s).differentiableWithinAt)
    (fun y hy hlt => ?_) hlow hz
  obtain ⟨M', hM, hM'⟩ := exists_between hlt
  obtain ⟨K, hKΩ, hK, hsub⟩ := hcpt M' hM
  -- the cut-off of `s (re f - c)`, one above the shifted level
  set c : ℝ := s * (M' - 1)
  have hc : ∀ v, s * ((f v).re - c) = s * (f v).re - M' + 1 := fun v => by
    simp only [c]
    linear_combination (1 - M') * hs2
  have hsub' : ∀ v ∈ Ω, (1 : ℝ) ≠ 0 → 1 < s * ((f v).re - c) → v ∈ K := fun v hv _ h =>
    hsub v hv (by linarith [hc v])
  have hint := setIntegral_ramp_eq_zero hΩ hf contDiffOn_const one_pos hK hKΩ hsub'
  simp only [fderiv_const_apply, zero_apply, zero_mul, sub_zero, mul_zero, add_zero, mul_one]
    at hint
  simp only [mul_assoc, integral_const_mul] at hint
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs2
  have hJ := eq_zero_of_setIntegral_eq_zero hΩ hK hKΩ
    (h := fun v => softRampDeriv 1 (s * ((f v).re - c)) * jacobian (fderiv ℝ f v))
    (((continuous_softRampDeriv one_pos).comp_continuousOn (continuousOn_const.mul
      ((Complex.continuous_re.comp_continuousOn hf.continuousOn).sub continuousOn_const))).mul
        (continuousOn_jacobian hΩ (hf.of_le one_le_two)))
    (fun v hv => mul_nonneg (softRampDeriv_mem_Icc one_pos _).1 (jacobian_nonneg (hA v hv)))
    (fun v hv hvK => by
      rw [softRampDeriv_eq_zero one_pos (not_lt.1 fun h => hvK (hsub' v hv one_ne_zero h)),
        zero_mul])
    ((mul_eq_zero.1 hint).resolve_left hs0) hy
  have hpos : 1 < s * ((f y).re - c) := by linarith [hc y]
  have hA0 := eq_zero_of_jacobian_eq_zero (hA y hy)
    ((mul_eq_zero.1 hJ).resolve_left (softRampDeriv_pos one_pos hpos).ne')
  have hg : HasFDerivAt (fun v => s * (f v).re) (s • Complex.reCLM.comp (fderiv ℝ f y)) y :=
    (Complex.reCLM.hasFDerivAt.comp y (hd y hy).hasFDerivAt).const_mul s
  rw [hg.fderiv, hA0]
  simp

/-- **The imaginary part.**  For a real part in `[0, 1]`, the imaginary part signed by `t` stays
below `M` if it goes below every higher level and the sets where it is above one and the real part
away from `0` and `1` lie in compact subsets. -/
theorem im_le_of_compact {t M : ℝ} (ht : t = 1 ∨ t = -1)
    (hre : ∀ z ∈ Ω, (f z).re ∈ Icc (0 : ℝ) 1) (hlow : ∀ M' > M, ∃ z ∈ Ω, t * (f z).im < M')
    (hcpt : ∀ ε > 0, ∀ M' > M, ∃ K ⊆ Ω, IsCompact K ∧
      ∀ z ∈ Ω, (f z).re ∈ Icc ε (1 - ε) → M' < t * (f z).im → z ∈ K)
    {z : ℂ} (hz : z ∈ Ω) : t * (f z).im ≤ M := by
  have ht0 : t ≠ 0 := by rcases ht with h | h <;> simp [h]
  have ht2 : t * t = 1 := by rcases ht with h | h <;> simp [h]
  have hd : ∀ z ∈ Ω, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
  refine le_of_fderiv_eq_zero (g := fun z => t * (f z).im) hΩ hΩ'
    (fun y hy => ((Complex.imCLM.differentiableAt.comp y (hd y hy)).const_mul t).differentiableWithinAt)
    (fun y hy hlt => ?_) hlow hz
  have hg : HasFDerivAt (fun v => t * (f v).im) (t • Complex.imCLM.comp (fderiv ℝ f y)) y :=
    (Complex.imCLM.hasFDerivAt.comp y (hd y hy).hasFDerivAt).const_mul t
  rw [hg.fderiv]
  suffices h0 : fderiv ℝ f y = 0 by simp [h0]
  refine eq_zero_of_jacobian_eq_zero (hA y hy) ?_
  by_cases hedge : (f y).re = 0 ∨ (f y).re = 1
  · -- a local extremum of the real part
    have hzero : fderiv ℝ (fun v => (f v).re) y = 0 := by
      rcases hedge with h | h
      · refine IsLocalMin.fderiv_eq_zero ?_
        filter_upwards [hΩ.mem_nhds hy] with v hv using h ▸ (hre v hv).1
      · refine IsLocalMax.fderiv_eq_zero ?_
        filter_upwards [hΩ.mem_nhds hy] with v hv using h ▸ (hre v hv).2
    simp [jacobian, ← fderiv_re_apply (hd y hy), hzero]
  obtain ⟨hne0, hne1⟩ := not_or.1 hedge
  have h0 : 0 < (f y).re := lt_of_le_of_ne (hre y hy).1 (Ne.symm hne0)
  have h1 : (f y).re < 1 := lt_of_le_of_ne (hre y hy).2 hne1
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min h0 (sub_pos.2 h1))
  obtain ⟨M', hM, hM'⟩ := exists_between hlt
  obtain ⟨K, hKΩ, hK, hsub⟩ := hcpt ε hε M' hM
  set a : ℂ → ℝ := fun v => (f v).re
  set G : ℂ → ℝ := fun v => softRamp ε (a v) * softRamp ε (1 - a v)
  set T : ℂ → ℝ := fun v => t * (f v).im - M' + 1
  have ha : ContDiffOn ℝ 2 a Ω := Complex.reCLM.contDiff.comp_contDiffOn hf
  have him : ContDiffOn ℝ 2 (fun v => (f v).im) Ω := Complex.imCLM.contDiff.comp_contDiffOn hf
  have hF : ContDiffOn ℝ 1 (fun v => G v * softRamp 1 (T v)) Ω :=
    (((contDiff_softRamp hε).comp_contDiffOn (ha.of_le one_le_two)).mul
      ((contDiff_softRamp hε).comp_contDiffOn
        (contDiffOn_const.sub (ha.of_le one_le_two)))).mul
      ((contDiff_softRamp one_pos).comp_contDiffOn
        (((contDiffOn_const.mul (him.of_le one_le_two)).sub contDiffOn_const).add
          contDiffOn_const))
  have hout : ∀ v ∈ Ω, v ∉ K → G v * softRampDeriv 1 (T v) = 0 ∧ G v * softRamp 1 (T v) = 0 := by
    intro v hv hvK
    by_cases hG : G v = 0
    · simp [hG]
    obtain ⟨hG1, hG2⟩ := ne_zero_and_ne_zero_of_mul hG
    have e1 : ε < a v := not_le.1 fun h => hG1 (softRamp_eq_zero h)
    have e2 : ε < 1 - a v := not_le.1 fun h => hG2 (softRamp_eq_zero h)
    have e3 : T v ≤ 1 := not_lt.1 fun h => hvK (hsub v hv ⟨e1.le, by linarith⟩
      (by simp only [T] at h; linarith))
    simp [softRamp_eq_zero e3, softRampDeriv_eq_zero one_pos e3]
  have hint := setIntegral_wedge_eq_zero hΩ hK hKΩ hF (fun v hv hvK => (hout v hv hvK).2) ha
  have hJ := eq_zero_of_setIntegral_eq_zero hΩ hK hKΩ
    (h := fun v => G v * softRampDeriv 1 (T v) * jacobian (fderiv ℝ f v))
    (((((contDiff_softRamp hε).continuous.comp_continuousOn ha.continuousOn).mul
      ((contDiff_softRamp hε).continuous.comp_continuousOn
        (continuousOn_const.sub ha.continuousOn))).mul
      ((continuous_softRampDeriv one_pos).comp_continuousOn
        (((continuousOn_const.mul him.continuousOn).sub continuousOn_const).add
          continuousOn_const))).mul (continuousOn_jacobian hΩ (hf.of_le one_le_two)))
    (fun v hv => mul_nonneg (mul_nonneg (mul_nonneg (softRamp_nonneg hε _) (softRamp_nonneg hε _))
      (softRampDeriv_mem_Icc one_pos _).1) (jacobian_nonneg (hA v hv)))
    (fun v hv hvK => by rw [(hout v hv hvK).1, zero_mul]) ?_ hy
  · have hy1 : 1 < T y := by simp only [T]; linarith
    have hG : 0 < G y := mul_pos (softRamp_pos hε ((lt_min_iff.1 hε').1))
      (softRamp_pos hε ((lt_min_iff.1 hε').2))
    exact (mul_eq_zero.1 hJ).resolve_left (mul_pos hG (softRampDeriv_pos one_pos hy1)).ne'
  · calc ∫ v in Ω, G v * softRampDeriv 1 (T v) * jacobian (fderiv ℝ f v)
        = ∫ v in Ω, (-t) * (fderiv ℝ (fun v => G v * softRamp 1 (T v)) v 1 *
            fderiv ℝ a v Complex.I -
            fderiv ℝ (fun v => G v * softRamp 1 (T v)) v Complex.I * fderiv ℝ a v 1) := by
          refine setIntegral_congr_fun hΩ.measurableSet fun v hv => ?_
          have hav : HasFDerivAt a (Complex.reCLM.comp (fderiv ℝ f v)) v :=
            Complex.reCLM.hasFDerivAt.comp v (hd v hv).hasFDerivAt
          have hTv : HasFDerivAt T (t • Complex.imCLM.comp (fderiv ℝ f v)) v :=
            (((Complex.imCLM.hasFDerivAt.comp v (hd v hv).hasFDerivAt).const_mul t).sub_const
              M').add_const 1
          have hG₀ : HasFDerivAt (fun w => softRamp ε (a w)) _ v :=
            (hasDerivAt_softRamp hε (a v)).comp_hasFDerivAt v hav
          have hG₁ : HasFDerivAt (fun w => softRamp ε (1 - a w)) _ v :=
            (hasDerivAt_softRamp hε (1 - a v)).comp_hasFDerivAt (f := fun w => 1 - a w) v
              (hav.const_sub 1)
          have hT₁ : HasFDerivAt (fun w => softRamp 1 (T w)) _ v :=
            (hasDerivAt_softRamp one_pos (T v)).comp_hasFDerivAt v hTv
          have hGv : HasFDerivAt G _ v := hG₀.fun_mul hG₁
          rw [(hGv.fun_mul hT₁).fderiv, hav.fderiv]
          simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
            Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, jacobian]
          linear_combination (-(G v * softRampDeriv 1 (T v) *
            ((fderiv ℝ f v 1).re * (fderiv ℝ f v Complex.I).im -
              (fderiv ℝ f v Complex.I).re * (fderiv ℝ f v 1).im))) * ht2
      _ = 0 := by rw [integral_const_mul, hint, mul_zero]

end FloerTheory.BorderedNice
