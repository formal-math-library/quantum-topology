/-
Stokes' theorem for parts of curves that are bounded by zeros of the form.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VanishingForm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stokes' theorem for parts of curves

A part of a curve in the cotangent bundle whose frontier is sent to zeros of a primitive of the form
`dp ∧ dq` has area zero, whatever the frontier looks like: the primitive is cut off where it is
small, and the derivative of the cut-off function is bounded by the area form.

## Main results

* `KnotContact.setIntegral_curl_eq_zero`: the theorem for one-forms of the plane.
* `KnotContact.liouvillePairing_eq_zero_of_isCompact`: parts of curves have no area.
-/

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {X : Space → Space} {u : ℂ → Phase} {M : Set ℂ} {z : ℂ}

private theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [h1.deriv_eq, deriv_const]
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [h1.deriv_eq, deriv_const]

/-- The exterior derivative of a one-form with compact support has integral zero. -/
private theorem integral_curl_eq_zero {A : ℂ → ℂ →L[ℝ] ℝ} (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) :
    ∫ z, (fderiv ℝ A z 1 Complex.I - fderiv ℝ A z Complex.I 1) = 0 := by
  have h1 (v w : ℂ) : Integrable (fun z => fderiv ℝ A z v w) ∧ ∫ z, fderiv ℝ A z v w = 0 := by
    have h2 : ContDiff ℝ 1 fun z => A z w := hA.clm_apply contDiff_const
    have h3 (z : ℂ) : fderiv ℝ (fun z => A z w) z v = fderiv ℝ A z v w := by
      rw [fderiv_clm_apply (hA.differentiable one_ne_zero z) (differentiableAt_const w)]
      simp
    have h4 : HasCompactSupport fun z => A z w := hc.comp_left (g := fun B : ℂ →L[ℝ] ℝ => B w) rfl
    have h5 : Integrable fun z => fderiv ℝ (fun z => A z w) z v :=
      ((h2.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport (h4.fderiv_apply (𝕜 := ℝ) v)
    have h6 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ => (1 : ℝ)) (g := fun z => A z w) (v := v) (by simp) (by simpa using h5)
      (by simpa using h2.continuous.integrable_of_hasCompactSupport h4)
      (fun _ _ => differentiableAt_const _) fun z _ => h2.differentiable one_ne_zero z
    simp only [h3] at h5 h6
    exact ⟨h5, by simpa using h6⟩
  rw [integral_sub (h1 _ _).1 (h1 _ _).1, (h1 _ _).2, (h1 _ _).2, sub_zero]

/-- **Stokes' theorem for a one-form that vanishes at the frontier**, as measured by `d`. -/
theorem setIntegral_curl_eq_zero (hM : IsOpen M) {A : ℂ → ℂ →L[ℝ] ℝ} {d E : ℂ → ℝ}
    (hA : ContDiffOn ℝ 1 A M) (hd : ContDiffOn ℝ 1 d M) (hpos : ∀ z ∈ M, 0 < d z)
    (hK : ∀ ε > 0, IsCompact {z ∈ M | ε ≤ d z}) (hE : IntegrableOn E M)
    (h1 : ∀ z ∈ M, |fderiv ℝ A z 1 Complex.I - fderiv ℝ A z Complex.I 1| ≤ E z)
    (h2 : ∀ z ∈ M, |fderiv ℝ d z 1 * A z Complex.I - fderiv ℝ d z Complex.I * A z 1| ≤ d z * E z) :
    ∫ z in M, (fderiv ℝ A z 1 Complex.I - fderiv ℝ A z Complex.I 1) = 0 := by
  set s := Real.smoothTransition with hs
  have hs' : ContDiff ℝ 1 s := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t, ‖deriv s t * (t + 1)‖ ≤ C :=
    ((hs'.continuous_deriv le_rfl).mul (continuous_id.add continuous_const)
      ).bounded_above_of_compact_support (.intro (isCompact_Icc (a := 0) (b := 1)) fun t ht => by
        simp [hs, deriv_smoothTransition_eq_zero ht])
  -- the forms that are cut off
  set B : ℕ → ℂ → ℂ →L[ℝ] ℝ := fun n => M.indicator fun z => s ((n + 1) * d z - 1) • A z with hB
  have hB0 (n : ℕ) {z : ℂ} (hz : z ∉ {z ∈ M | ((n : ℝ) + 1)⁻¹ ≤ d z}) : B n z = 0 := by
    by_cases hzM : z ∈ M
    · have h3 : d z < ((n : ℝ) + 1)⁻¹ := not_le.1 fun h => hz ⟨hzM, h⟩
      have h4 : ((n : ℝ) + 1) * d z < 1 := by
        rwa [← lt_inv_mul_iff₀ (by positivity), mul_one]
      simp only [hB, indicator_of_mem hzM]
      rw [hs, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    · exact indicator_of_notMem hzM _
  have hKn (n : ℕ) := hK ((n : ℝ) + 1)⁻¹ (by positivity)
  have hBM (n : ℕ) {z : ℂ} (hz : z ∈ M) :
      B n =ᶠ[𝓝 z] fun z => s ((n + 1) * d z - 1) • A z := by
    filter_upwards [hM.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  have hBK (n : ℕ) {z : ℂ} (hz : z ∉ M) : B n =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(hKn n).isClosed.isOpen_compl.mem_nhds fun h => hz h.1] with w hw
    exact hB0 n hw
  have hBs (n : ℕ) : ContDiff ℝ 1 (B n) := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ M
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hBM n hz)
      exact (hs'.contDiffAt.comp z ((contDiffAt_const.mul (hd.contDiffAt (hM.mem_nhds hz))).sub
        contDiffAt_const)).smul (hA.contDiffAt (hM.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hBK n hz)
  have hBc (n : ℕ) {z : ℂ} (hz : z ∈ M) :
      fderiv ℝ (B n) z 1 Complex.I - fderiv ℝ (B n) z Complex.I 1 =
        s ((n + 1) * d z - 1) * (fderiv ℝ A z 1 Complex.I - fderiv ℝ A z Complex.I 1) +
          deriv s ((n + 1) * d z - 1) * ((n + 1) *
            (fderiv ℝ d z 1 * A z Complex.I - fderiv ℝ d z Complex.I * A z 1)) := by
    have h3 := ((hA.contDiffAt (hM.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have h4 := ((hd.contDiffAt (hM.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have h5 := (hs'.differentiable one_ne_zero ((n + 1) * d z - 1)).hasDerivAt.comp_hasFDerivAt z
      ((h4.const_mul ((n : ℝ) + 1)).sub_const 1)
    rw [((h5.smul h3).congr_of_eventuallyEq (hBM n hz)).fderiv]
    simp
    ring
  have h0 (n : ℕ) :
      ∫ z in M, (fderiv ℝ (B n) z 1 Complex.I - fderiv ℝ (B n) z Complex.I 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [(hBK n hz).fderiv_eq]]
    exact integral_curl_eq_zero (hBs n) (.intro (hKn n) fun z hz => hB0 n hz)
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) z => fderiv ℝ (B n) z 1 Complex.I - fderiv ℝ (B n) z Complex.I 1)
    (fun z => (1 + C) * E z) (fun n => ?_) (hE.const_mul _) (fun n => ?_) ?_)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (h0 n).symm)
  · have h3 := (hBs n).continuous_fderiv one_ne_zero
    exact (((h3.clm_apply continuous_const).clm_apply continuous_const).sub
      ((h3.clm_apply continuous_const).clm_apply continuous_const)).aestronglyMeasurable
  · refine (ae_restrict_iff' hM.measurableSet).2 (.of_forall fun z hz => ?_)
    have hE0 : 0 ≤ E z := (abs_nonneg _).trans (h1 z hz)
    have h3 := mul_le_mul_of_nonneg_right (hC ((n + 1) * d z - 1)) hE0
    rw [Real.norm_eq_abs, sub_add_cancel, abs_mul, abs_of_pos (mul_pos (by positivity) (hpos z hz)),
      mul_assoc, mul_assoc] at h3
    rw [hBc n hz]
    refine (norm_add_le _ _).trans ((add_le_add ?_ (le_trans ?_ h3)).trans_eq
      (one_add_mul C (E z)).symm)
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (h1 z hz)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 z hz) (by positivity))
        (abs_nonneg _)
  · refine (ae_restrict_iff' hM.measurableSet).2 (.of_forall fun z hz => ?_)
    refine tendsto_const_nhds.congr' ?_
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * d z - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) ((tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop).atTop_mul_const (hpos z hz))
    filter_upwards [h3.eventually_gt_atTop 1] with n hn
    rw [hBc n hz, hs, Real.smoothTransition.one_of_one_le hn.le,
      deriv_smoothTransition_eq_zero fun h => hn.not_ge h.2, one_mul, zero_mul, add_zero]

/-- The form `p dq - d⟨p, X⟩` pulled back by a map of the plane. -/
def pulledForm (X : Space → Space) (u : ℂ → Phase) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (u z).2).comp ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ u z)) -
    fderiv ℝ (fun z => ⟪(u z).2, X (u z).1⟫) z

theorem pulledForm_apply (hX : ContDiff ℝ ∞ X) (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    pulledForm X u z v = ⟪(u z).2, (fderiv ℝ u z v).1⟫ -
      fderiv ℝ (fun x : Phase => ⟪x.2, X x.1⟫) (u z) (fderiv ℝ u z v) :=
  have h : ContDiff ℝ ∞ fun x : Phase => ⟪x.2, X x.1⟫ := contDiff_snd.inner ℝ (hX.comp contDiff_fst)
  congrArg (fun A : ℂ →L[ℝ] ℝ => ⟪(u z).2, (fderiv ℝ u z v).1⟫ - A v)
    ((h.differentiable (by simp) _).hasFDerivAt.comp z hu.hasFDerivAt).fderiv

theorem contDiffOn_pulledForm (hX : ContDiff ℝ ∞ X) (hM : IsOpen M)
    (hu : ContDiffOn ℝ ∞ u M) : ContDiffOn ℝ 1 (pulledForm X u) M :=
  (((innerSL ℝ).contDiff.comp_contDiffOn (hu.of_le (by simp)).snd).clm_comp
    (contDiffOn_const.clm_comp (hu.fderiv_of_isOpen hM (WithTop.coe_le_coe.2 le_top)))).sub
      ((hu.snd.inner ℝ (hX.comp_contDiffOn hu.fst)).fderiv_of_isOpen hM
        (WithTop.coe_le_coe.2 le_top))

/-- The exterior derivative of the form is `dp ∧ dq`. -/
theorem fderiv_pulledForm (hX : ContDiff ℝ ∞ X) (hu : ContDiffAt ℝ ∞ u z) :
    fderiv ℝ (pulledForm X u) z 1 Complex.I - fderiv ℝ (pulledForm X u) z Complex.I 1 =
      liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) := by
  have h1 : HasFDerivAt (fderiv ℝ u) _ z := ((hu.fderiv_right (m := 1)
    (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (hu.differentiableAt (by simp)).hasFDerivAt
  have hFu : ContDiffAt ℝ ∞ (fun z => ⟪(u z).2, X (u z).1⟫) z :=
    hu.snd.inner ℝ (hX.contDiffAt.comp z hu.fst)
  have h3 : HasFDerivAt (fderiv ℝ fun z => ⟪(u z).2, X (u z).1⟫) _ z := ((hFu.fderiv_right (m := 1)
    (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  have h4 : HasFDerivAt (pulledForm X u) _ z := (((innerSL ℝ).hasFDerivAt.comp z h2.snd).clm_comp
    ((hasFDerivAt_const (ContinuousLinearMap.fst ℝ Space Space) z).clm_comp h1)).sub h3
  have h5 : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    hu.isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
  have h6 : fderiv ℝ (fderiv ℝ fun z => ⟪(u z).2, X (u z).1⟫) z 1 Complex.I =
      fderiv ℝ (fderiv ℝ fun z => ⟪(u z).2, X (u z).1⟫) z Complex.I 1 :=
    hFu.isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
  rw [h4.fderiv, liouvillePairing]
  simp [h5, h6, innerSL_apply_apply ℝ]

/-- A curve in the zeros of the form has no area. -/
theorem liouvillePairing_eq_zero_of_formSize (hX : ContDiff ℝ ∞ X) (hM : IsOpen M)
    (hu : ContDiffOn ℝ ∞ u M) (h0 : ∀ z ∈ M, (u z).2 ≠ 0 ∧ formSize X (u z) = 0) (hz : z ∈ M) :
    liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) = 0 := by
  have h1 : ∀ y ∈ M, pulledForm X u y = 0 := fun y hy => ContinuousLinearMap.ext fun v => by
    obtain ⟨h2, h3⟩ := (formSize_eq_zero_iff (h0 y hy).1).1 (h0 y hy).2
    rw [pulledForm_apply hX ((hu.contDiffAt (hM.mem_nhds hy)).differentiableAt (by simp)),
      inner_sub_fderiv hX, h2, h3]
    simp
  have h2 : pulledForm X u =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [hM.mem_nhds hz] with y hy using h1 y hy
  rw [← fderiv_pulledForm hX (hu.contDiffAt (hM.mem_nhds hz)), h2.fderiv_eq]
  simp

/-- **Stokes' theorem on a part of a curve** that is bounded by zeros of the form: if its area is
nowhere negative, it is zero. -/
theorem liouvillePairing_eq_zero_of_isCompact (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X)
    (hM : IsOpen M) (hu : ContDiffOn ℝ ∞ u M) (hpos : ∀ z ∈ M, 0 < formSize X (u z))
    (hK : ∀ ε > 0, IsCompact {z ∈ M | ε ≤ formSize X (u z)}) {g : ℂ → ℝ}
    (hg : ∀ z ∈ M, ∀ v : ℂ, ‖v‖ = 1 →
      ‖(fderiv ℝ u z v).1‖ ≤ g z ∧ ‖(fderiv ℝ u z v).2‖ ≤ ‖(u z).2‖ * g z)
    (hi : IntegrableOn (fun z => ‖(u z).2‖ * g z ^ 2) M)
    (h0 : ∀ z ∈ M, 0 ≤ liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)) (hz : z ∈ M) :
    liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) = 0 := by
  obtain ⟨C, hC⟩ := exists_formSize_bounds hX hc
  have hd := contDiff_formSize hX
  have hu' {z : ℂ} (hz : z ∈ M) := hu.contDiffAt (hM.mem_nhds hz)
  have hω : ∀ z ∈ M, |liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)| ≤
      (2 + 2 * C ^ 2) * (‖(u z).2‖ * g z ^ 2) := fun z hz => by
    obtain ⟨h1, h2⟩ := hg z hz 1 norm_one
    obtain ⟨h3, h4⟩ := hg z hz Complex.I Complex.norm_I
    have h0 : 0 ≤ ‖(u z).2‖ * g z := (norm_nonneg _).trans h2
    have h5 := (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) h0)
    have h6 := (abs_real_inner_le_norm _ _).trans (mul_le_mul h4 h1 (norm_nonneg _) h0)
    refine (abs_sub _ _).trans ((add_le_add h5 h6).trans ?_)
    have h7 : 0 ≤ C ^ 2 * (‖(u z).2‖ * g z ^ 2) := by positivity
    linarith
  have key : ∫ z in M, liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) = 0 := by
    refine (setIntegral_congr_fun hM.measurableSet fun z hz => fderiv_pulledForm hX (hu' hz)
      ).symm.trans (setIntegral_curl_eq_zero hM (contDiffOn_pulledForm hX hM hu)
        ((hd.comp_contDiffOn hu).of_le (by simp)) hpos hK (hi.const_mul (2 + 2 * C ^ 2))
        (fun z hz => fderiv_pulledForm hX (hu' hz) ▸ hω z hz) fun z hz => ?_)
    have h1 (v : ℂ) (hv : ‖v‖ = 1) := (hC (u z)).2 _ _ (hg z hz v hv).1 (hg z hz v hv).2
    have h2 := (hu' hz).differentiableAt (by simp)
    have h3 : fderiv ℝ (formSize X ∘ u) z = (fderiv ℝ (formSize X) (u z)).comp (fderiv ℝ u z) :=
      ((hd.differentiable (by simp) _).hasFDerivAt.comp z h2.hasFDerivAt).fderiv
    have h5 := Real.sq_sqrt (hpos z hz).le
    obtain ⟨h6, h7⟩ := h1 1 norm_one
    obtain ⟨h8, h9⟩ := h1 Complex.I Complex.norm_I
    have h10 := mul_le_mul h7 h8 (abs_nonneg _) ((abs_nonneg _).trans h7)
    have h11 := mul_le_mul h9 h6 (abs_nonneg _) ((abs_nonneg _).trans h9)
    rw [← abs_mul] at h10 h11
    rw [h3, pulledForm_apply hX h2, pulledForm_apply hX h2]
    refine (abs_sub _ _).trans ((add_le_add h10 h11).trans ?_)
    have h12 : 0 ≤ formSize X (u z) * (‖(u z).2‖ * g z ^ 2) :=
      mul_nonneg (hpos z hz).le (by positivity)
    calc _ = 2 * C ^ 2 * (√(formSize X (u z)) ^ 2 * (‖(u z).2‖ * g z ^ 2)) := by ring
      _ ≤ _ := by
        rw [h5, Function.comp_apply]
        linarith
  have hd1 := hu.continuousOn_fderiv_of_isOpen hM (by simp)
  have hx := hd1.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hy := hd1.clm_apply (continuousOn_const (c := Complex.I))
  have hcont : ContinuousOn
      (fun z => liouvillePairing (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)) M :=
    (hx.snd.inner hy.fst).sub (hy.snd.inner hx.fst)
  exact Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem hM.measurableSet h0) ((hi.const_mul _).mono'
      (hcont.aestronglyMeasurable hM.measurableSet)
        (ae_restrict_of_forall_mem hM.measurableSet hω))).1 key) hM hcont continuousOn_const hz

end KnotContact

end
