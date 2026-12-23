/-
Almost holomorphic maps of plane domains: the Jacobian and integration by parts.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Almost holomorphic maps of plane domains

A real linear map `A` of `ℂ` is almost complex linear when `A i - i A 1` is small against `A 1`.
Then the Jacobian bounds the square of the norm.  A compactly supported function against the
differential of another has integral zero, and a cut-off off the negative numbers makes the test
functions that use this up to an edge on which the real part is constant.

## Main definitions

* `FloerTheory.BorderedNice.jacobian`: the Jacobian of a real linear map of `ℂ`.
* `FloerTheory.BorderedNice.softRamp`: the cut-off.

## Main results

* `FloerTheory.BorderedNice.norm_sq_le_two_mul_jacobian`: the Jacobian bounds the square.
* `FloerTheory.BorderedNice.setIntegral_wedge_eq_zero`: integration by parts.
-/

open Set MeasureTheory Filter Topology ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedNice

/-- The Jacobian of a real linear map of the plane, read on `1` and `i`. -/
def jacobian (A : ℂ →L[ℝ] ℂ) : ℝ :=
  (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im

/-- The Jacobian is the determinant. -/
theorem jacobian_eq_det (A : ℂ →L[ℝ] ℂ) : jacobian A = A.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [jacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

variable {A : ℂ →L[ℝ] ℂ}

/-- An almost complex linear map has Jacobian at least half of the square of its value at `1`. -/
theorem norm_sq_le_two_mul_jacobian
    (hA : ‖A Complex.I - Complex.I * A 1‖ ≤ 1 / 4 * ‖A 1‖) : ‖A 1‖ ^ 2 ≤ 2 * jacobian A := by
  have h : jacobian A = ‖A 1‖ ^ 2 + (conj (A 1) * (A Complex.I - Complex.I * A 1)).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [jacobian]
    ring
  have h' : -(‖A 1‖ * (1 / 4 * ‖A 1‖)) ≤
      (conj (A 1) * (A Complex.I - Complex.I * A 1)).im := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  nlinarith [sq_nonneg ‖A 1‖]

/-- Its Jacobian is not negative. -/
theorem jacobian_nonneg (hA : ‖A Complex.I - Complex.I * A 1‖ ≤ 1 / 4 * ‖A 1‖) :
    0 ≤ jacobian A := by
  nlinarith [norm_sq_le_two_mul_jacobian hA, sq_nonneg ‖A 1‖]

/-- An almost complex linear map is bounded by its value at `1`. -/
theorem norm_apply_le_three_mul (hA : ‖A Complex.I - Complex.I * A 1‖ ≤ 1 / 4 * ‖A 1‖) (v : ℂ) :
    ‖A v‖ ≤ 3 * ‖A 1‖ * ‖v‖ := by
  have hI : ‖A Complex.I‖ ≤ 5 / 4 * ‖A 1‖ := by
    refine (norm_le_norm_sub_add (A Complex.I) (Complex.I * A 1)).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have hv : A v = v.re • A 1 + v.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  calc ‖A v‖ ≤ |v.re| * ‖A 1‖ + |v.im| * ‖A Complex.I‖ := by
        rw [hv]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖A 1‖ + ‖v‖ * (5 / 4 * ‖A 1‖) := by
        gcongr
        exacts [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
    _ ≤ 3 * ‖A 1‖ * ‖v‖ := by nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg (A 1))]

/-- An almost complex linear map with Jacobian zero is zero. -/
theorem eq_zero_of_jacobian_eq_zero (hA : ‖A Complex.I - Complex.I * A 1‖ ≤ 1 / 4 * ‖A 1‖)
    (h : jacobian A = 0) : A = 0 := by
  have h1 : ‖A 1‖ = 0 := by nlinarith [norm_sq_le_two_mul_jacobian hA, norm_nonneg (A 1)]
  refine ContinuousLinearMap.ext fun v => ?_
  have := norm_apply_le_three_mul hA v
  rw [h1, mul_zero, zero_mul] at this
  simpa using norm_le_zero_iff.1 this

/-- The cut-off: zero up to `ε`, then `t + ε² / t - 2 ε`. -/
def softRamp (ε t : ℝ) : ℝ :=
  max t ε + ε ^ 2 / max t ε - 2 * ε

/-- Its derivative. -/
def softRampDeriv (ε t : ℝ) : ℝ :=
  1 - ε ^ 2 / max t ε ^ 2

variable {ε : ℝ}

/-- The cut-off is zero up to `ε`. -/
theorem softRamp_eq_zero {t : ℝ} (ht : t ≤ ε) : softRamp ε t = 0 := by
  rw [softRamp, max_eq_right ht]
  field_simp
  ring

/-- So is its derivative. -/
theorem softRampDeriv_eq_zero (hε : 0 < ε) {t : ℝ} (ht : t ≤ ε) : softRampDeriv ε t = 0 := by
  rw [softRampDeriv, max_eq_right ht, div_self (by positivity), sub_self]

/-- The derivative of the cut-off is continuous. -/
theorem continuous_softRampDeriv (hε : 0 < ε) : Continuous (softRampDeriv ε) := by
  refine continuous_const.sub (continuous_const.div ((continuous_id.max continuous_const).pow 2)
    fun t => ?_)
  exact (pow_pos (lt_of_lt_of_le hε (le_max_right _ _)) 2).ne'

/-- The derivative is as stated. -/
theorem hasDerivAt_softRamp (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (softRamp ε) (softRampDeriv ε t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := ε) (fun s hs => ?_) ?_
    (continuous_softRampDeriv hε).continuousAt t
  · rcases lt_or_gt_of_ne hs with h | h
    · rw [softRampDeriv_eq_zero hε h.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => softRamp_eq_zero hr.le)
    · have hs0 : s ≠ 0 := (hε.trans h).ne'
      have hd : HasDerivAt (fun r => r + ε ^ 2 / r - 2 * ε)
          (1 + (0 * s - ε ^ 2 * 1) / s ^ 2) s :=
        ((hasDerivAt_id s).add ((hasDerivAt_const s (ε ^ 2)).div (hasDerivAt_id s) hs0)).sub_const _
      rw [softRampDeriv, max_eq_left h.le]
      have he : 1 - ε ^ 2 / s ^ 2 = 1 + (0 * s - ε ^ 2 * 1) / s ^ 2 := by ring
      rw [he]
      exact hd.congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun r hr => by simp [softRamp, max_eq_left hr.le])
  · have hm : ∀ r : ℝ, max r ε ≠ 0 := fun r => (lt_of_lt_of_le hε (le_max_right _ _)).ne'
    exact (((continuous_id.max continuous_const).add (continuous_const.div
      (continuous_id.max continuous_const) hm)).sub continuous_const).continuousAt

/-- The cut-off is continuously differentiable. -/
theorem contDiff_softRamp (hε : 0 < ε) : ContDiff ℝ 1 (softRamp ε) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_softRamp hε t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_softRamp hε t).deriv]
  exact continuous_softRampDeriv hε

/-- The derivative lies between zero and one. -/
theorem softRampDeriv_mem_Icc (hε : 0 < ε) (t : ℝ) : softRampDeriv ε t ∈ Icc (0 : ℝ) 1 := by
  have h : ε ^ 2 / max t ε ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hε.le (le_max_right _ _) 2
  have h' : 0 ≤ ε ^ 2 / max t ε ^ 2 := by positivity
  constructor <;> simp only [softRampDeriv] <;> linarith

/-- The derivative is positive beyond `ε`. -/
theorem softRampDeriv_pos (hε : 0 < ε) {t : ℝ} (ht : ε < t) : 0 < softRampDeriv ε t := by
  rw [softRampDeriv, max_eq_left ht.le, sub_pos, div_lt_one (by nlinarith)]
  exact pow_lt_pow_left₀ ht hε.le two_ne_zero

/-- The cut-off is not negative. -/
theorem softRamp_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ softRamp ε t := by
  set m := max t ε
  have hm : 0 < m := lt_of_lt_of_le hε (le_max_right _ _)
  have h : m + ε ^ 2 / m - 2 * ε = (m - ε) ^ 2 / m := by
    field_simp
    ring
  show 0 ≤ m + ε ^ 2 / m - 2 * ε
  rw [h]
  positivity

/-- The cut-off is positive beyond `ε`. -/
theorem softRamp_pos (hε : 0 < ε) {t : ℝ} (ht : ε < t) : 0 < softRamp ε t := by
  have htp : 0 < t := hε.trans ht
  rw [softRamp, max_eq_left ht.le,
    show t + ε ^ 2 / t - 2 * ε = (t - ε) ^ 2 / t by field_simp; ring]
  have : 0 < t - ε := by linarith
  positivity

/-- The cut-off is at most its derivative up to one. -/
theorem softRamp_le_deriv (hε : 0 < ε) {t : ℝ} (ht : t ≤ 1) :
    softRamp ε t ≤ softRampDeriv ε t := by
  rcases le_or_gt t ε with h | h
  · rw [softRamp_eq_zero h, softRampDeriv_eq_zero hε h]
  have htp : 0 < t := hε.trans h
  have he : softRamp ε t = t * softRampDeriv ε t - 2 * ε * (t - ε) / t := by
    simp only [softRamp, softRampDeriv, max_eq_left h.le]
    field_simp
    ring
  have h2 : 0 ≤ 2 * ε * (t - ε) / t :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) htp.le
  rw [he]
  nlinarith [(softRampDeriv_mem_Icc hε t).1]

/-- Beyond zero the derivative tends to one as `ε` tends to zero. -/
theorem tendsto_softRampDeriv {t : ℝ} (ht : 0 < t) :
    Tendsto (fun δ => softRampDeriv δ t) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun δ : ℝ => 1 - δ ^ 2 / t ^ 2) (𝓝[>] 0) (𝓝 (1 - 0 ^ 2 / t ^ 2)) :=
    (continuous_const.sub ((continuous_pow 2).div_const _)).continuousWithinAt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with δ hδ
  rw [softRampDeriv, max_eq_left hδ.le]

/-- **Integration by parts.**  The differential of a function with compact support in `Ω` wedged
with that of another one integrates to zero over `Ω`. -/
theorem setIntegral_wedge_eq_zero {Ω K : Set ℂ} {F b : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω) (hF0 : ∀ z ∈ Ω, z ∉ K → F z = 0)
    (hb : ContDiffOn ℝ 2 b Ω) :
    ∫ z in Ω, (fderiv ℝ F z 1 * fderiv ℝ b z Complex.I -
      fderiv ℝ F z Complex.I * fderiv ℝ b z 1) = 0 := by
  have hb1 : ContDiffOn ℝ 1 (fderiv ℝ b) Ω := hb.fderiv_of_isOpen hΩ le_rfl
  set G : ℂ → ℂ → ℝ := fun v => Ω.indicator fun z => F z * fderiv ℝ b z v with hG
  have hG0 : ∀ v z, z ∉ K → G v z = 0 := fun v z hz => by
    simp only [hG]
    by_cases h : z ∈ Ω
    · rw [indicator_of_mem h, hF0 z h hz, zero_mul]
    · exact indicator_of_notMem h _
  have hGc : ∀ v, ContDiff ℝ 1 (G v) := fun v => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ Ω
    · refine ((hF.contDiffAt (hΩ.mem_nhds hz)).mul
        ((hb1.contDiffAt (hΩ.mem_nhds hz)).clm_apply (contDiffAt_const (c := v)))).congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hz] with w hw using indicator_of_mem hw _
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKΩ h)] with w hw
      exact hG0 v w hw
  have hGs : ∀ v, HasCompactSupport (G v) := fun v => HasCompactSupport.intro hK (hG0 v)
  have hint : ∀ v w, Integrable fun z => fderiv ℝ (G v) z w := fun v w =>
    (((hGc v).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hGs v).fderiv_apply ℝ w)
  have hzero : ∀ v w, ∫ z, fderiv ℝ (G v) z w = 0 := fun v w => by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℝ)) (g := G v) (v := w) (by simp) (by simpa using hint v w)
      (by simpa using (hGc v).continuous.integrable_of_hasCompactSupport (hGs v))
      (fun _ _ => differentiableAt_const _) fun z _ => (hGc v).differentiable one_ne_zero z
    simpa using h
  have hd : ∀ z ∈ Ω, ∀ v w, fderiv ℝ (G v) z w =
      fderiv ℝ F z w * fderiv ℝ b z v + F z * fderiv ℝ (fderiv ℝ b) z w v := fun z hz v w => by
    have he : G v =ᶠ[𝓝 z] fun y => F y * fderiv ℝ b y v := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using indicator_of_mem hy _
    have h1 := (hb1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
    have h2 := (hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
    rw [he.fderiv_eq, fderiv_fun_mul h2 (h1.clm_apply (differentiableAt_const v)),
      fderiv_clm_apply h1 (differentiableAt_const v)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hout : ∀ z, z ∉ Ω → ∀ v w, fderiv ℝ (G v) z w = 0 := fun z hz v w => by
    have he : G v =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKΩ h)] with y hy
      exact hG0 v y hy
    simp [he.fderiv_eq]
  calc ∫ z in Ω, (fderiv ℝ F z 1 * fderiv ℝ b z Complex.I -
        fderiv ℝ F z Complex.I * fderiv ℝ b z 1)
      = ∫ z in Ω, (fderiv ℝ (G Complex.I) z 1 - fderiv ℝ (G 1) z Complex.I) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
        have hs := (hb.contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt (by simp) 1 Complex.I
        simp only [hd z hz]
        rw [hs]
        ring
    _ = ∫ z, (fderiv ℝ (G Complex.I) z 1 - fderiv ℝ (G 1) z Complex.I) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hout z hz]
    _ = 0 := by simp [integral_sub (hint _ _) (hint _ _), hzero]

end FloerTheory.BorderedNice
