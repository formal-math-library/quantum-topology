import Canon.Lemmas.FurtherNotions.WeilPetersson.Shell
import Canon.Lemmas.FurtherNotions.WeilPetersson.Stokes
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Beltrami differential of a field along the axis of a dilation

Let `D` be a vector field on the upper half-plane with a bounded Beltrami differential `μ`, which
the dilation `w ↦ e ^ L w` changes by the infinitesimal isometry `a w² + b w + c`.  If `D` is nearly
real near the real line, then the integral of `μ dw² / w²` over the half-shell `1 ≤ |w| < e ^ L` has
the real part `π b / 2`.  In the coordinate `log w` the half-shell is a rectangle, and the integral
is one over its boundary by Stokes' theorem.

## Main results

* `FurtherNotions.WeilPetersson.setIntegral_shell_log`: integrals over a half-shell in the coordinate
  `log w`.
* `FurtherNotions.WeilPetersson.integrableOn_shell_beltrami`,
  `FurtherNotions.WeilPetersson.re_setIntegral_shell_beltrami`: the integral of `μ dw² / w²`.
-/

open MeasureTheory UpperHalfPlane Set
open scoped ComplexConjugate

namespace FurtherNotions.WeilPetersson

/-- The logarithms of the points of a half-shell form a rectangle. -/
theorem image_exp_rectangle (L : ℝ) : Complex.exp '' (Ico 0 L ×ℂ Ioo 0 Real.pi) =
    {z | ‖z‖ ∈ Ico 1 (Real.exp L)} ∩ upperHalfPlaneSet := by
  ext z
  constructor
  · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖Complex.exp ζ‖ ∈ Ico 1 (Real.exp L)
      rw [Complex.norm_exp]
      exact ⟨Real.one_le_exp h1.1, Real.exp_lt_exp.2 h1.2⟩
    · change 0 < (Complex.exp ζ).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo h2)
  · rintro ⟨h2, h1 : 0 < z.im⟩
    have h0 : z ≠ 0 := by
      rintro rfl
      simp at h1
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
    refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log h0⟩
    · rw [mem_preimage, Complex.log_re]
      exact ⟨Real.log_nonneg h2.1, (Real.log_lt_iff_lt_exp hpos).2 h2.2⟩
    · rw [mem_preimage, Complex.log_im]
      exact ⟨(Complex.arg_nonneg_iff.2 h1.le).lt_of_ne fun h =>
        h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2, Complex.arg_lt_pi_iff.2 (.inr h1.ne')⟩

/-- An integral over a half-shell in the coordinate `log w`. -/
theorem setIntegral_shell_log (f : ℍ → ℂ) (L : ℝ) :
    ∫ w in (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 (Real.exp L), f w =
      ∫ x in Ico 0 L ×ˢ Ioo 0 Real.pi, (1 / Real.sin x.2 ^ 2) •
        f (ofComplex (Complex.exp (x.1 + x.2 * Complex.I))) := by
  have hm : MeasurableSet ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 (Real.exp L)) :=
    measurableSet_Ico.preimage continuous_coe.norm.measurable
  have hm' : MeasurableSet {z : ℂ | ‖z‖ ∈ Ico 1 (Real.exp L)} :=
    measurableSet_Ico.preimage continuous_norm.measurable
  have hU : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hR : MeasurableSet (Ico 0 L ×ℂ Ioo 0 Real.pi) :=
    (measurableSet_Ico.preimage Complex.measurable_re).inter
      (measurableSet_Ioo.preimage Complex.measurable_im)
  have h : ∀ z ∈ upperHalfPlaneSet, (1 / z.im ^ 2) •
      ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 (Real.exp L)).indicator f (ofComplex z) =
      {z : ℂ | ‖z‖ ∈ Ico 1 (Real.exp L)}.indicator (fun z => (1 / z.im ^ 2) •
        f (ofComplex z)) z := by
    intro z hz
    by_cases hz' : ‖z‖ ∈ Ico 1 (Real.exp L)
    · rw [indicator_of_mem (s := {z : ℂ | ‖z‖ ∈ Ico 1 (Real.exp L)}) hz', indicator_of_mem]
      rwa [ofComplex_apply_of_im_pos hz]
    · rw [indicator_of_notMem (s := {z : ℂ | ‖z‖ ∈ Ico 1 (Real.exp L)}) hz', indicator_of_notMem,
        smul_zero]
      rwa [ofComplex_apply_of_im_pos hz]
  have hinj : InjOn Complex.exp (Ico 0 L ×ℂ Ioo 0 Real.pi) := fun z hz w hw h => by
    rw [← Complex.log_exp (x := z), ← Complex.log_exp (x := w), h]
    · linarith [hw.2.1, Real.pi_pos]
    · exact hw.2.2.le
    · linarith [hz.2.1, Real.pi_pos]
    · exact hz.2.2.le
  rw [← integral_indicator hm, integral_upperHalfPlane, setIntegral_congr_fun hU h,
    setIntegral_indicator hm', inter_comm, ← image_exp_rectangle,
    integral_image_eq_integral_abs_det_fderiv_smul volume hR
      (fun ζ _ => ((Complex.hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      hinj, ← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
  refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun x hx => ?_
  have hsin := (Real.sin_pos_of_mem_Ioo hx.2).ne'
  have hx' : (Complex.measurableEquivRealProd.symm x : ℂ) = x.1 + x.2 * Complex.I :=
    Complex.mk_eq_add_mul_I _ _
  have him : (Complex.exp (x.1 + x.2 * Complex.I)).im = Real.exp x.1 * Real.sin x.2 := by
    rw [Complex.exp_im]
    simp
  simp only [hx', him, smul_smul]
  congr 1
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq, Complex.norm_exp]
  field_simp

section Field

variable {D : ℍ → ℂ} (hD : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im})

/-- The vector field `D` in the coordinate `log w`. -/
noncomputable def logField (D : ℍ → ℂ) (ζ : ℂ) : ℂ :=
  D (ofComplex (Complex.exp ζ)) * Complex.exp (-ζ)

/-- The exponential of a point of the strip. -/
theorem exp_im_pos {ζ : ℂ} (hζ : ζ.im ∈ Ioo 0 Real.pi) : 0 < (Complex.exp ζ).im := by
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hζ)

include hD

/-- The derivative by `ζ̄` of a vector field in the coordinate `ζ = log w`. -/
theorem fderiv_logField {ζ : ℂ} (hζ : ζ.im ∈ Ioo 0 Real.pi) :
    DifferentiableAt ℝ (logField D) ζ ∧
      Complex.I • fderiv ℝ (logField D) ζ 1 - fderiv ℝ (logField D) ζ Complex.I =
        2 * Complex.I * (beltrami D (ofComplex (Complex.exp ζ)) *
          (conj (Complex.exp ζ) / Complex.exp ζ)) := by
  have hpos := exp_im_pos hζ
  have h1 : HasFDerivAt (D ∘ ofComplex) (fderiv ℝ (D ∘ ofComplex) (Complex.exp ζ))
      (Complex.exp ζ) :=
    ((hD.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hpos)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h2 := h1.comp ζ ((Complex.hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ)
  have h3 : HasFDerivAt (fun ζ : ℂ => Complex.exp (-ζ)) _ ζ :=
    ((Complex.hasDerivAt_exp (-ζ)).comp ζ (hasDerivAt_neg ζ)).hasFDerivAt.restrictScalars ℝ
  have h4 : HasFDerivAt (logField D) _ ζ := h2.mul h3
  refine ⟨h4.differentiableAt, ?_⟩
  have hT : ∀ (T : ℂ →L[ℝ] ℂ) (w : ℂ), Complex.I * T w - T (Complex.I * w) =
      Complex.I * (T 1 + Complex.I * T Complex.I) * conj w := fun T w => by
    have e : ∀ v : ℂ, T v = v.re * T 1 + v.im * T Complex.I := fun v => by
      conv_lhs => rw [← Complex.re_add_im v, ← mul_one (v.re : ℂ), ← Complex.real_smul,
        ← Complex.real_smul, map_add, map_smul, map_smul]
      simp
    have hc : conj w = w.re - w.im * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [e w, e (Complex.I * w), hc]
    simp only [Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_neg]
    linear_combination (-(w.re : ℂ) * T Complex.I + w.im * T 1 +
      w.im * T Complex.I * Complex.I) * Complex.I_mul_I
  rw [h4.fderiv, beltrami, ofComplex_apply_of_im_pos hpos]
  have h5 := hT (fderiv ℝ (D ∘ ofComplex) (Complex.exp ζ)) (Complex.exp ζ)
  rw [Complex.exp_neg] at *
  simp
  linear_combination (Complex.exp ζ)⁻¹ * h5

/-- **The integral of a Beltrami differential over a half-shell**: its real part is `π / 2` times
the rate with which the field stretches the axis. -/
theorem re_setIntegral_shell_beltrami {C : ℝ}
    (hC : ∀ z : ℍ, ‖beltrami D z‖ ≤ C ∧ ‖D z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2)) {L : ℝ} (hL : 0 < L)
    {a b c : ℝ} (hinv : ∀ z : ℍ, D ((⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • z) /
      Real.exp L - D z = a * (z : ℂ) ^ 2 + b * z + c)
    (hre : ∀ ε > 0, ∃ δ > 0, ∀ z : ℍ, ‖(z : ℂ)‖ ≤ Real.exp L → z.im < δ → |(D z).im| < ε) :
    (∫ w in (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 (Real.exp L),
      beltrami D w * (1 / (w : ℂ) ^ 2) * w.im ^ 2).re = Real.pi / 2 * b := by
  set H : ℂ → ℂ := fun ζ => beltrami D (ofComplex (Complex.exp ζ)) *
    (conj (Complex.exp ζ) / Complex.exp ζ) with hH
  have hHC : ∀ ζ, ‖H ζ‖ ≤ C := fun ζ => by
    rw [hH]
    simp only [norm_mul, norm_div, Complex.norm_conj]
    rw [div_self (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)), mul_one]
    exact (hC _).1
  have hHc : ContinuousOn H {ζ | ζ.im ∈ Ioo 0 Real.pi} := by
    have h1 : ContinuousOn (fun ζ => beltrami D (ofComplex (Complex.exp ζ)))
        {ζ | ζ.im ∈ Ioo 0 Real.pi} := by
      refine (continuous_beltrami hD).comp_continuousOn
        (ofComplex.continuousOn.comp (by fun_prop) fun ζ hζ => ?_)
      have := exp_im_pos hζ
      simpa [ofComplex] using this
    exact h1.mul (Continuous.continuousOn (Continuous.div₀ (by fun_prop) (by fun_prop)
      Complex.exp_ne_zero))
  have hvol : volume (Ico 0 L ×ˢ Ioo 0 Real.pi) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ioo_lt_top
  have hS : MeasurableSet (Ico 0 L ×ˢ Ioo 0 Real.pi) := measurableSet_Ico.prod measurableSet_Ioo
  have hint : IntegrableOn (fun x : ℝ × ℝ => H (x.1 + x.2 * Complex.I))
      (Ico 0 L ×ˢ Ioo 0 Real.pi) :=
    .of_bound hvol ((hHc.comp (by fun_prop) fun x hx => by
      simpa using hx.2).aestronglyMeasurable hS) C (.of_forall fun x => hHC _)
  -- the integral in the coordinate `log w`
  have e1 : ∫ w in (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 (Real.exp L),
      beltrami D w * (1 / (w : ℂ) ^ 2) * w.im ^ 2 =
      ∫ x in Ico 0 L ×ˢ Ioo 0 Real.pi, H (x.1 + x.2 * Complex.I) := by
    rw [setIntegral_shell_log]
    refine setIntegral_congr_fun hS fun x hx => ?_
    have hpos : 0 < (Complex.exp (x.1 + x.2 * Complex.I)).im := exp_im_pos (by simpa using hx.2)
    have hsin := (Real.sin_pos_of_mem_Ioo hx.2).ne'
    have h0 := Complex.exp_ne_zero (x.1 + x.2 * Complex.I)
    have him : ((ofComplex (Complex.exp (x.1 + x.2 * Complex.I))).im : ℂ) ^ 2 =
        Real.sin x.2 ^ 2 * (Complex.exp (x.1 + x.2 * Complex.I) *
          conj (Complex.exp (x.1 + x.2 * Complex.I))) := by
      have e : (ofComplex (Complex.exp (x.1 + x.2 * Complex.I))).im =
          Real.exp x.1 * Real.sin x.2 := by
        rw [ofComplex_apply_of_im_pos hpos]
        change (Complex.exp (x.1 + x.2 * Complex.I)).im = _
        simp [Complex.exp_im]
      rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      push_cast
      simp
      ring
    have hcoe : ((ofComplex (Complex.exp (x.1 + x.2 * Complex.I)) : ℍ) : ℂ) =
        Complex.exp (x.1 + x.2 * Complex.I) := by
      rw [ofComplex_apply_of_im_pos hpos]
    simp only [hH, him, hcoe, Complex.real_smul]
    have hsin' : ((Real.sin x.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
    push_cast at hsin' ⊢
    field_simp
  -- Stokes' theorem on a smaller rectangle
  have key : ∀ ε ∈ Ioo 0 (Real.pi / 2), 2 * (∫ x in (0 : ℝ)..L, ∫ y in ε..Real.pi - ε,
      H (x + y * Complex.I)).re = b * (Real.pi - 2 * ε) +
        ((∫ x in (0 : ℝ)..L, (logField D (x + ε * Complex.I)).im) -
          ∫ x in (0 : ℝ)..L, (logField D (x + (Real.pi - ε : ℝ) * Complex.I)).im) := by
    intro ε hε
    have hπ : ε ≤ Real.pi - ε := by linarith [hε.2]
    have hsub : Icc ε (Real.pi - ε) ⊆ Ioo 0 Real.pi := fun y hy =>
      ⟨hε.1.trans_le hy.1, hy.2.trans_lt (by linarith [hε.1])⟩
    have hFc : ContinuousOn (logField D) {ζ | ζ.im ∈ Ioo 0 Real.pi} := fun ζ hζ =>
      (fderiv_logField hD hζ).1.continuousAt.continuousWithinAt
    have hFx : ∀ y ∈ Icc ε (Real.pi - ε), Continuous fun x : ℝ => logField D (x + y * Complex.I) :=
      fun y hy => hFc.comp_continuous (by fun_prop) fun x => by simpa using hsub hy
    have hFy : ∀ x : ℝ, ContinuousOn (fun y : ℝ => logField D (x + y * Complex.I))
        (uIcc ε (Real.pi - ε)) := fun x => hFc.comp (by fun_prop) fun y hy => by
      rw [uIcc_of_le hπ] at hy
      simpa using hsub hy
    have h := Complex.integral_boundary_rect_of_differentiableOn_real (logField D) ⟨0, ε⟩
      ⟨L, Real.pi - ε⟩ (fun ζ hζ => ?_) ?_
    · dsimp only at h
      have h1 : ∫ x in (0 : ℝ)..L, ∫ y in ε..Real.pi - ε,
          Complex.I • fderiv ℝ (logField D) (x + y * Complex.I) 1 -
            fderiv ℝ (logField D) (x + y * Complex.I) Complex.I = 2 * Complex.I *
          ∫ x in (0 : ℝ)..L, ∫ y in ε..Real.pi - ε, H (x + y * Complex.I) := by
        simp only [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr
          fun y hy => ?_
        rw [uIcc_of_le hπ] at hy
        exact (fderiv_logField hD (by simpa using hsub hy)).2
      have h2 : (∫ y in ε..Real.pi - ε, logField D (L + y * Complex.I)) -
          ∫ y in ε..Real.pi - ε, logField D ((0 : ℝ) + y * Complex.I) =
          ∫ y in ε..Real.pi - ε, (a * Complex.exp (y * Complex.I) + b +
            c * Complex.exp (-(y * Complex.I))) := by
        rw [← intervalIntegral.integral_sub (hFy L).intervalIntegrable
          (hFy 0).intervalIntegrable]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hπ] at hy
        have hpos : 0 < (Complex.exp (y * Complex.I)).im := exp_im_pos (by simpa using hsub hy)
        have h5 := hinv ⟨_, hpos⟩
        have h6 : (⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) •
            (⟨Complex.exp (y * Complex.I), hpos⟩ : ℍ) =
              ofComplex (Complex.exp (L + y * Complex.I)) := by
          refine UpperHalfPlane.ext ?_
          have h7 : 0 < (Complex.exp (L + y * Complex.I)).im := exp_im_pos (by simpa using hsub hy)
          rw [ofComplex_apply_of_im_pos h7]
          simp [Complex.exp_add]
        have h7 := Complex.exp_ne_zero (y * Complex.I)
        have h8 := Complex.exp_ne_zero L
        rw [h6] at h5
        simp only [logField, Complex.ofReal_zero, zero_add, neg_add, Complex.exp_add,
          Complex.exp_neg] at h5 ⊢
        rw [ofComplex_apply_of_im_pos hpos]
        rw [Complex.ofReal_exp] at h5
        linear_combination (Complex.exp (y * Complex.I))⁻¹ * h5 +
          (a * Complex.exp (y * Complex.I) + b) * mul_inv_cancel₀ h7
      have h3 : (∫ y in ε..Real.pi - ε, (a * Complex.exp (y * Complex.I) + b +
            c * Complex.exp (-(y * Complex.I)))).re = b * (Real.pi - 2 * ε) := by
        have h5 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := ε)
          (b := Real.pi - ε) (f := fun y : ℝ => (a * Complex.exp (y * Complex.I) + b +
            c * Complex.exp (-(y * Complex.I)))) (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [← Complex.reCLM_apply, ← h5]
        have h6 : ∀ y : ℝ, Complex.reCLM (a * Complex.exp (y * Complex.I) + b +
            c * Complex.exp (-(y * Complex.I))) = (a + c) * Real.cos y + b := fun y => by
          simp [Complex.exp_re]
          ring
        simp only [h6]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp
        ring
      have h9 : ∀ y ∈ Icc ε (Real.pi - ε), (∫ x in (0 : ℝ)..L, logField D (x + y * Complex.I)).im =
          ∫ x in (0 : ℝ)..L, (logField D (x + y * Complex.I)).im := fun y hy =>
        (Complex.imCLM.intervalIntegral_comp_comm ((hFx y hy).intervalIntegrable _ _)).symm
      rw [h1] at h
      have h10 := congrArg Complex.im h
      have h11 := congrArg Complex.re h2
      rw [h3, Complex.sub_re] at h11
      rw [Complex.sub_im, Complex.add_im, Complex.sub_im, h9 _ ⟨le_rfl, hπ⟩, h9 _ ⟨hπ, le_rfl⟩,
        smul_eq_mul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_im, mul_assoc,
        ← Complex.ofReal_ofNat, Complex.im_ofReal_mul, Complex.I_mul_im] at h10
      linarith
    · refine (fderiv_logField hD (hsub ?_)).1.differentiableWithinAt
      have := hζ.2
      rwa [uIcc_of_le hπ] at this
    · have hI : IntegrableOn (fun ζ => 2 * Complex.I * H ζ)
          (uIcc 0 L ×ℂ uIcc ε (Real.pi - ε)) := by
        refine ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc)
          ((hHc.mono fun ζ hζ => hsub ?_).const_mul _)
        have := hζ.2
        rwa [uIcc_of_le hπ] at this
      refine hI.congr_fun (fun ζ hζ => (fderiv_logField hD (hsub ?_)).2.symm)
        ((measurableSet_uIcc.preimage Complex.measurable_re).inter
          (measurableSet_uIcc.preimage Complex.measurable_im))
      have := hζ.2
      rwa [uIcc_of_le hπ] at this
  -- the small rectangles fill the rectangle
  have hfill : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      ‖(∫ x in Ico 0 L ×ˢ Ioo 0 Real.pi, H (x.1 + x.2 * Complex.I)) -
        ∫ x in (0 : ℝ)..L, ∫ y in ε..Real.pi - ε, H (x + y * Complex.I)‖ ≤ C * (2 * L * ε) := by
    intro ε hε
    have hsub : Ico 0 L ×ˢ Ioo ε (Real.pi - ε) ⊆ Ico 0 L ×ˢ Ioo 0 Real.pi :=
      prod_mono subset_rfl (Ioo_subset_Ioo hε.1.le (by linarith [hε.1]))
    have hπ : ε ≤ Real.pi - ε := by linarith [hε.2]
    have h1 : ∫ x in (0 : ℝ)..L, ∫ y in ε..Real.pi - ε, H (x + y * Complex.I) =
        ∫ x in Ico 0 L ×ˢ Ioo ε (Real.pi - ε), H (x.1 + x.2 * Complex.I) := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ (hint.mono_set hsub),
        intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
        ← integral_Ico_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
      rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo]
    rw [h1, ← setIntegral_sdiff (measurableSet_Ico.prod measurableSet_Ioo) hint hsub]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hvol)
      fun x _ => hHC _).trans_eq ?_
    rw [measureReal_sdiff hsub (measurableSet_Ico.prod measurableSet_Ioo) hvol.ne,
      Measure.volume_eq_prod, measureReal_prod_prod, measureReal_prod_prod,
      Real.volume_real_Ico_of_le hL.le, Real.volume_real_Ioo_of_le Real.pi_pos.le,
      Real.volume_real_Ioo_of_le hπ]
    ring
  -- the field is nearly real near the real line
  set K := C * (1 + Real.exp L ^ 2)
  have hIm : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc 0 L, ∀ y ∈ Ioo 0 Real.pi, Real.sin y < δ →
      |(logField D (x + y * Complex.I)).im| ≤ η + K * Real.sin y := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := hre η hη
    refine ⟨δ / Real.exp L, div_pos hδ (Real.exp_pos _), fun x hx y hy hs => ?_⟩
    have hsin := Real.sin_pos_of_mem_Ioo hy
    have hpos : 0 < (Complex.exp (x + y * Complex.I)).im := exp_im_pos (by simpa using hy)
    have hn : ‖Complex.exp (x + y * Complex.I)‖ = Real.exp x := by simp [Complex.norm_exp]
    have him : (Complex.exp (x + y * Complex.I)).im = Real.exp x * Real.sin y := by
      simp [Complex.exp_im]
    have hxL : Real.exp x ≤ Real.exp L := Real.exp_le_exp.2 hx.2
    have h1 := (h ⟨_, hpos⟩ (hn.trans_le hxL) (by
      change (Complex.exp (x + y * Complex.I)).im < δ
      rw [him]
      rw [lt_div_iff₀ (Real.exp_pos _)] at hs
      nlinarith)).le
    have h2 := (hC ⟨_, hpos⟩).2
    change _ ≤ C * (1 + ‖Complex.exp (x + y * Complex.I)‖ ^ 2) at h2
    rw [hn] at h2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I).1
    have h3 : |(D ⟨_, hpos⟩).re| ≤ K := (Complex.abs_re_le_norm _).trans (h2.trans (by
      simp only [K]
      gcongr))
    have h4 : (Complex.exp (-(x + y * Complex.I))).re = Real.exp (-x) * Real.cos y := by
      simp [Complex.exp_re]
    have h5 : (Complex.exp (-(x + y * Complex.I))).im = -(Real.exp (-x) * Real.sin y) := by
      simp [Complex.exp_im]
    have h6 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.1])
    rw [logField, ofComplex_apply_of_im_pos hpos, Complex.mul_im, h4, h5]
    have h7 : |Real.exp (-x) * Real.cos y| ≤ 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ h6 (abs_nonneg _) (Real.abs_cos_le_one y)
    have h8 : |-(Real.exp (-x) * Real.sin y)| ≤ Real.sin y := by
      rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hsin]
      exact mul_le_of_le_one_left hsin.le h6
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_comm η]
    refine add_le_add (mul_le_mul h3 h8 (abs_nonneg _) ((abs_nonneg _).trans h3)) ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) h7).trans h1
  have hlim : ∀ η > 0, |2 * (∫ x in Ico 0 L ×ˢ Ioo 0 Real.pi, H (x.1 + x.2 * Complex.I)).re -
      b * Real.pi| ≤ 2 * L * η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := hIm η hη
    have hK : 0 ≤ K := mul_nonneg ((norm_nonneg _).trans (hC I).1) (by positivity)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        |2 * (∫ x in Ico 0 L ×ˢ Ioo 0 Real.pi, H (x.1 + x.2 * Complex.I)).re - b * Real.pi| ≤
          2 * L * η + (4 * C * L + 2 * |b| + 2 * L * K) * ε := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (half_pos Real.pi_pos))] with ε hε
      have hε' : ε ∈ Ioo 0 (Real.pi / 2) := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
      have hs1 : Real.sin ε ≤ ε := Real.sin_le hε.1.le
      have hδ' : Real.sin ε < δ := hs1.trans_lt (hε.2.trans_le (min_le_left _ _))
      have hb : ∀ y ∈ Ioo 0 Real.pi, Real.sin y = Real.sin ε →
          |∫ x in (0 : ℝ)..L, (logField D (x + y * Complex.I)).im| ≤ (η + K * ε) * L := by
        intro y hy hye
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
          (f := fun x : ℝ => (logField D (x + y * Complex.I)).im) (C := η + K * ε) fun x hx => by
            rw [uIoc_of_le hL.le] at hx
            refine (h x ⟨hx.1.le, hx.2⟩ y hy (hye ▸ hδ')).trans ?_
            rw [hye]
            gcongr
        rwa [sub_zero, abs_of_pos hL] at this
      have h1 := hb ε ⟨hε.1, by linarith [hε'.2, Real.pi_pos]⟩ rfl
      have h2 := hb (Real.pi - ε) ⟨by linarith [hε'.2, Real.pi_pos], by linarith [hε.1]⟩
        (Real.sin_pi_sub ε)
      have h3 := key ε hε'
      have h4 := (Complex.abs_re_le_norm _).trans (hfill ε hε')
      rw [Complex.sub_re] at h4
      rw [abs_le] at h1 h2 h4 ⊢
      have h5 := mul_le_mul_of_nonneg_right (le_abs_self b) hε.1.le
      have h6 := mul_le_mul_of_nonneg_right (neg_abs_le b) hε.1.le
      constructor <;> linarith
    refine ge_of_tendsto ?_ hev
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ => 2 * L * η + (4 * C * L + 2 * |b| + 2 * L * K) * ε := by fun_prop
    simpa using this.tendsto 0
  rw [e1]
  have h0 := abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by
    have h := hlim (η / (2 * L)) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity), ← zero_add η] at h)
  linarith

/-- The integrand is integrable over a half-shell. -/
theorem integrableOn_shell_beltrami {C : ℝ} (hC : ∀ z : ℍ, ‖beltrami D z‖ ≤ C) (R : ℝ) :
    IntegrableOn (fun w : ℍ => beltrami D w * (1 / (w : ℂ) ^ 2) * w.im ^ 2)
      ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Ico 1 R) := by
  have him : ∀ w : ℍ, (w.im : ℂ) ≠ 0 := fun w => by exact_mod_cast w.im_ne_zero
  refine (integrableOn_shell (f := fun w : ℍ => beltrami D w * (conj (w : ℂ) / w) ^ 2 / w.im ^ 2)
    (C := C) ?_ (fun w => ?_)).congr_fun (fun w _ => ?_)
    (measurableSet_Ico.preimage continuous_coe.norm.measurable)
  · refine ((continuous_beltrami hD).mul ((Continuous.div₀ (by fun_prop) continuous_coe
      fun w => w.ne_zero).pow 2)).div₀ (by fun_prop) fun w => pow_ne_zero 2 (him w)
  · rw [norm_div, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 w.ne_zero), Complex.norm_real,
      Real.norm_of_nonneg w.im_pos.le, one_pow, mul_one, div_mul_cancel₀]
    · exact hC w
    · exact pow_ne_zero 2 w.im_ne_zero
  · have h0 := w.ne_zero
    have h1 : conj (w : ℂ) ≠ 0 := (map_ne_zero _).2 h0
    have h2 := him w
    simp only [petersson, map_div₀, map_one, map_pow, zpow_ofNat]
    field_simp

end Field

end FurtherNotions.WeilPetersson
