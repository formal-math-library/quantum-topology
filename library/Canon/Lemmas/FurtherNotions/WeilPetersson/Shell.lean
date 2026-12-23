/-
Integrals over the hyperbolic plane in polar coordinates.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# The product of a quadratic differential with the one of a dilation

The quadratic differential `dw² / w²` on the upper half-plane is invariant under dilations.  Its
Petersson product with a bounded quadratic differential `f(w) dw²` that is invariant under
`w ↦ R w` is an integral over the half-shell `1 ≤ |w| < R`.  In polar coordinates it is
`π / 2` times the integral of `w f(w) dw` from a point to its image.

## Main statements

* `FurtherNotions.WeilPetersson.integral_upperHalfPlane_polar`: polar coordinates.
* `FurtherNotions.WeilPetersson.integrableOn_shell`, `setIntegral_shell`: the product.
-/

open MeasureTheory UpperHalfPlane

namespace FurtherNotions.WeilPetersson

/-- The density of the hyperbolic area. -/
theorem measurable_density :
    Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 := by
  refine (Measurable.const_div ?_ _).pow_const _
  exact (Complex.measurable_im.comp measurable_coe).subtype_mk

/-- An integral over the hyperbolic plane in the coordinates of the half-plane. -/
theorem integral_upperHalfPlane (F : ℍ → ℂ) :
    ∫ w, F w = ∫ z in upperHalfPlaneSet, (1 / z.im ^ 2) • F (ofComplex z) := by
  rw [volume_def, integral_withDensity_eq_integral_smul measurable_density, ← range_coe,
    ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integral_map]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [NNReal.smul_def]

/-- Integrable functions on the hyperbolic plane in the coordinates of the half-plane. -/
theorem integrable_upperHalfPlane_iff {F : ℍ → ℂ} :
    Integrable F ↔
      IntegrableOn (fun z => (1 / z.im ^ 2) • F (ofComplex z)) upperHalfPlaneSet := by
  rw [volume_def, integrable_withDensity_iff_integrable_smul measurable_density, IntegrableOn,
    ← range_coe, ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integrable_map_iff]
  refine integrable_congr (.of_forall fun z => ?_)
  simp [NNReal.smul_def]

/-- The height of a point in polar coordinates. -/
theorem im_mul_exp (x : ℝ × ℝ) :
    ((x.1 : ℂ) * Complex.exp (x.2 * Complex.I)).im = x.1 * Real.sin x.2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- An integral over the hyperbolic plane in polar coordinates. -/
theorem integral_upperHalfPlane_polar (F : ℍ → ℂ) :
    ∫ w, F w = ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 Real.pi, (1 / (x.1 * Real.sin x.2 ^ 2)) •
      F (ofComplex (x.1 * Complex.exp (x.2 * Complex.I))) := by
  have hU : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hs : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [integral_upperHalfPlane, ← integral_indicator hU, ← Complex.integral_comp_polarCoord_symm,
    ← integral_indicator polarCoord.open_target.measurableSet, ← integral_indicator hs]
  congr 1
  funext x
  have hexp : (x.1 : ℂ) * Complex.exp (x.2 * Complex.I) = Complex.polarCoord.symm x := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp
  have him : (Complex.polarCoord.symm x).im = x.1 * Real.sin x.2 := by
    simp [Complex.polarCoord_symm_apply, Complex.sin_ofReal_re]
  have hup (z : ℂ) : z ∈ upperHalfPlaneSet ↔ 0 < z.im := Iff.rfl
  by_cases hx : x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi
  · have hsin : 0 < Real.sin x.2 := Real.sin_pos_of_mem_Ioo hx.2
    have hx1 : 0 < x.1 := hx.1
    have hmem : Complex.polarCoord.symm x ∈ upperHalfPlaneSet := by
      rw [hup, him]
      positivity
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by
      exact ⟨hx.1, (neg_neg_of_pos Real.pi_pos).trans hx.2.1, hx.2.2⟩)]
    rw [Set.indicator_of_mem hmem, him, smul_smul, hexp]
    congr 1
    field_simp
  · rw [Set.indicator_of_notMem hx]
    by_cases hx' : x ∈ polarCoord.target
    · rw [Set.indicator_of_mem hx', Set.indicator_of_notMem, smul_zero]
      rw [hup, him, not_lt]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx'.1)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 fun h => hx ⟨hx'.1, h, hx'.2.2⟩)
          hx'.2.1.le)
    · exact Set.indicator_of_notMem hx' _

variable {R C : ℝ} {f : ℍ → ℂ} (hf : Continuous f) (hC : ∀ w : ℍ, ‖f w‖ * w.im ^ 2 ≤ C)

include hf hC

omit hC in
/-- The product in polar coordinates is continuous. -/
theorem continuousOn_polar : ContinuousOn (fun x : ℝ × ℝ => Real.sin x.2 ^ 2 *
    (x.1 * Complex.exp (x.2 * Complex.I) ^ 2 *
      f (ofComplex (x.1 * Complex.exp (x.2 * Complex.I)))))
    (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) := by
  have h : ContinuousOn (fun x : ℝ × ℝ => f (ofComplex (x.1 * Complex.exp (x.2 * Complex.I))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) := by
    refine hf.comp_continuousOn (ofComplex.continuousOn.comp (by fun_prop) fun x hx => ?_)
    have : 0 < ((x.1 : ℂ) * Complex.exp (x.2 * Complex.I)).im := by
      rw [im_mul_exp]
      exact mul_pos hx.1 (Real.sin_pos_of_mem_Ioo hx.2)
    simpa [ofComplex] using this
  exact ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) h)

/-- The product is integrable over a half-shell. -/
theorem integrableOn_shell :
    IntegrableOn (petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f)
      ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R) := by
  have hm : MeasurableSet ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R) :=
    measurableSet_Ico.preimage continuous_coe.norm.measurable
  have hm' : MeasurableSet ((fun w : ℂ => ‖w‖) ⁻¹' Set.Ico 1 R) :=
    measurableSet_Ico.preimage continuous_norm.measurable
  have hU : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hF : Continuous (petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f) :=
    petersson_continuous 4 (continuous_const.div (continuous_coe.pow 2) fun w =>
      pow_ne_zero 2 w.ne_zero) hf
  have h : ∀ z ∈ upperHalfPlaneSet, (1 / z.im ^ 2) •
      ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R).indicator
        (petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f) (ofComplex z) =
      ((fun w : ℂ => ‖w‖) ⁻¹' Set.Ico 1 R).indicator (fun z => (1 / z.im ^ 2) •
        petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f (ofComplex z)) z := by
    intro z hz
    by_cases hz' : ‖z‖ ∈ Set.Ico 1 R
    · rw [Set.indicator_of_mem (s := (fun w : ℂ => ‖w‖) ⁻¹' Set.Ico 1 R) hz',
        Set.indicator_of_mem]
      rwa [ofComplex_apply_of_im_pos hz]
    · rw [Set.indicator_of_notMem (s := (fun w : ℂ => ‖w‖) ⁻¹' Set.Ico 1 R) hz',
        Set.indicator_of_notMem, smul_zero]
      rwa [ofComplex_apply_of_im_pos hz]
  rw [← integrable_indicator_iff hm, integrable_upperHalfPlane_iff, integrableOn_congr_fun h hU,
    IntegrableOn, integrable_indicator_iff hm', IntegrableOn, Measure.restrict_restrict hm']
  refine IntegrableOn.of_bound ?_ ?_ C (ae_restrict_of_forall_mem (hm'.inter hU) fun z hz => ?_)
  · refine (measure_mono fun z hz => ?_).trans_lt (measure_ball_lt_top (x := (0 : ℂ)) (r := R))
    simpa using hz.1.2
  · have hc : ContinuousOn (fun z : ℂ => petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f
        (ofComplex z)) upperHalfPlaneSet :=
      hF.comp_continuousOn (ofComplex.continuousOn.mono fun z hz => by simpa [ofComplex] using hz)
    have hd : ContinuousOn (fun z : ℂ => 1 / z.im ^ 2) upperHalfPlaneSet :=
      continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero 2 (ne_of_gt hz)
    exact ((hd.smul hc).mono Set.inter_subset_right).aestronglyMeasurable (hm'.inter hU)
  · have him : 0 < z.im := hz.2
    have h1 : 1 ≤ ‖z‖ := hz.1.1
    have hb := hC ⟨z, him⟩
    change ‖f ⟨z, him⟩‖ * z.im ^ 2 ≤ C at hb
    rw [ofComplex_apply_of_im_pos him, petersson, norm_smul, norm_mul, norm_mul, RCLike.norm_conj,
      norm_div, norm_pow, norm_one, norm_zpow, Complex.norm_real, norm_div, norm_pow, norm_one]
    change 1 / ‖z.im‖ ^ 2 * (1 / ‖z‖ ^ 2 * ‖f ⟨z, him⟩‖ * ‖z.im‖ ^ (4 : ℤ)) ≤ C
    rw [Real.norm_of_nonneg him.le]
    refine le_trans (le_of_eq ?_) ((div_le_self (by positivity) (one_le_pow₀ h1 (n := 2))).trans hb)
    field_simp

/-- **The product with the quadratic differential of a dilation** is `π / 2` times the difference of
the values of a primitive `Φ` of `w f(w)` at the two ends. -/
theorem setIntegral_shell {Φ : ℂ → ℂ} {P : ℂ} (hR : 1 < R)
    (hΦ : ∀ w : ℍ, HasDerivAt Φ (f w * w) w)
    (hP : ∀ w : ℍ, Φ (R * w) - Φ w = P) :
    ∫ w in (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R,
      petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f w = Real.pi / 2 * P := by
  have hm : MeasurableSet ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R) :=
    measurableSet_Ico.preimage continuous_coe.norm.measurable
  have hs : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hI : MeasurableSet (Set.Ico 1 R ×ˢ (Set.univ : Set ℝ)) := measurableSet_Ico.prod .univ
  let K : ℝ × ℝ → ℂ := fun x => Real.sin x.2 ^ 2 *
    (x.1 * Complex.exp (x.2 * Complex.I) ^ 2 * f (ofComplex (x.1 * Complex.exp (x.2 * Complex.I))))
  have hsub : Set.Ico 1 R ×ˢ Set.Ioo 0 Real.pi ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi :=
    Set.prod_mono (fun r hr => one_pos.trans_le hr.1) subset_rfl
  have hK : IntegrableOn K (Set.Ico 1 R ×ˢ Set.Ioo 0 Real.pi) := by
    refine .of_bound ?_ (((continuousOn_polar hf).mono hsub).aestronglyMeasurable
        (measurableSet_Ico.prod measurableSet_Ioo)) C
        (ae_restrict_of_forall_mem (measurableSet_Ico.prod measurableSet_Ioo) fun x hx => ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ioo_lt_top
    · have hpos : 0 < ((x.1 : ℂ) * Complex.exp (x.2 * Complex.I)).im := by
        rw [im_mul_exp]
        exact mul_pos (one_pos.trans_le hx.1.1) (Real.sin_pos_of_mem_Ioo hx.2)
      have h := hC ⟨_, hpos⟩
      have him : (⟨(x.1 : ℂ) * Complex.exp (x.2 * Complex.I), hpos⟩ : ℍ).im =
        x.1 * Real.sin x.2 := im_mul_exp x
      have hx1 : 1 ≤ x.1 := hx.1.1
      simp only [K, ofComplex_apply_of_im_pos hpos, norm_mul, norm_pow,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, abs_of_pos (one_pos.trans_le hx1)]
      rw [him] at h
      refine le_trans ?_ h
      have := norm_nonneg (f ⟨_, hpos⟩)
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (f ⟨_, hpos⟩)) (sq_nonneg (Real.sin x.2)))
        (mul_nonneg (one_pos.le.trans hx1) (sub_nonneg.2 hx1))]
  have hinter : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) ∩ (Set.Ico 1 R ×ˢ (Set.univ : Set ℝ)) =
      Set.Ico 1 R ×ˢ Set.Ioo 0 Real.pi := by
    ext ⟨r, a⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ico, Set.mem_univ,
      and_true]
    constructor
    · tauto
    · rintro ⟨h, h'⟩
      exact ⟨⟨by linarith, h'⟩, h⟩
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi, (1 / (x.1 * Real.sin x.2 ^ 2)) •
      ((fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 R).indicator
        (petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) f)
        (ofComplex (x.1 * Complex.exp (x.2 * Complex.I))) =
      (Set.Ico 1 R ×ˢ (Set.univ : Set ℝ)).indicator K x := by
    intro x hx
    have hsin : 0 < Real.sin x.2 := Real.sin_pos_of_mem_Ioo hx.2
    have hx1 : 0 < x.1 := hx.1
    have hpos : 0 < ((x.1 : ℂ) * Complex.exp (x.2 * Complex.I)).im := by
      rw [im_mul_exp]
      positivity
    have hnorm : ‖(x.1 : ℂ) * Complex.exp (x.2 * Complex.I)‖ = x.1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hx1.le]
    by_cases hx' : x.1 ∈ Set.Ico 1 R
    · rw [Set.indicator_of_mem (show x ∈ Set.Ico 1 R ×ˢ (Set.univ : Set ℝ) from ⟨hx', trivial⟩),
        Set.indicator_of_mem]
      · simp only [K, petersson, ofComplex_apply_of_im_pos hpos]
        have hconj : (starRingEnd ℂ) (Complex.exp (x.2 * Complex.I)) =
            (Complex.exp (x.2 * Complex.I))⁻¹ := by
          rw [← Complex.exp_conj, ← Complex.exp_neg]
          simp
        have him : (⟨(x.1 : ℂ) * Complex.exp (x.2 * Complex.I), hpos⟩ : ℍ).im =
            x.1 * Real.sin x.2 := im_mul_exp x
        have h0 := Complex.exp_ne_zero (x.2 * Complex.I)
        have h1' : (x.1 : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
        have h2' : ((Real.sin x.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
        rw [him]
        simp only [map_div₀, map_pow, map_mul, hconj, map_one, Complex.conj_ofReal,
          Complex.real_smul]
        push_cast at h2' ⊢
        field_simp
      · rw [ofComplex_apply_of_im_pos hpos]
        change ‖(x.1 : ℂ) * Complex.exp (x.2 * Complex.I)‖ ∈ Set.Ico 1 R
        rwa [hnorm]
    · rw [Set.indicator_of_notMem (s := Set.Ico 1 R ×ˢ (Set.univ : Set ℝ)) (fun h => hx' h.1),
        Set.indicator_of_notMem, smul_zero]
      rw [ofComplex_apply_of_im_pos hpos]
      change ¬ ‖(x.1 : ℂ) * Complex.exp (x.2 * Complex.I)‖ ∈ Set.Ico 1 R
      rwa [hnorm]
  rw [← integral_indicator hm, integral_upperHalfPlane_polar, setIntegral_congr_fun hs h1,
    setIntegral_indicator hI, hinter, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod _ ?_]
  · have h2 : ∀ a ∈ Set.Ioo 0 Real.pi, ∫ r in Set.Ico 1 R, K (r, a) = Real.sin a ^ 2 * P := by
      intro a ha
      have hd : ∀ r ∈ Set.uIcc 1 R, HasDerivAt (fun r : ℝ =>
          (Real.sin a : ℂ) ^ 2 * Φ (r * Complex.exp (a * Complex.I))) (K (r, a)) r := fun r hr => by
        rw [Set.uIcc_of_le hR.le] at hr
        have hpos : 0 < ((r : ℂ) * Complex.exp (a * Complex.I)).im := by
          rw [im_mul_exp (r, a)]
          exact mul_pos (one_pos.trans_le hr.1) (Real.sin_pos_of_mem_Ioo ha)
        have h := hΦ ⟨_, hpos⟩
        have h' := (h.comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const
          (Complex.exp (a * Complex.I)))).comp_ofReal.const_mul ((Real.sin a : ℂ) ^ 2)
        refine h'.congr_deriv ?_
        simp only [K, ofComplex_apply_of_im_pos hpos]
        ring
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_]
      · have hpos : 0 < (Complex.exp (a * Complex.I)).im := by
          simpa using (im_mul_exp (1, a)).trans_gt (by simpa using Real.sin_pos_of_mem_Ioo ha)
        rw [← mul_sub, ← hP ⟨_, hpos⟩]
        simp
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hR.le]
        exact (continuousOn_polar hf).comp (f := fun r : ℝ => (r, a)) (by fun_prop)
          fun r hr => ⟨one_pos.trans_le hr.1, ha⟩
    have h3 : ∫ a in Set.Ioo 0 Real.pi, (Real.sin a : ℂ) ^ 2 * P = Real.pi / 2 * P := by
      have : ∫ a in Set.Ioo 0 Real.pi, (Real.sin a : ℂ) ^ 2 =
          ((∫ a in (0 : ℝ)..Real.pi, Real.sin a ^ 2 : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
          ← integral_complex_ofReal]
        simp
      rw [integral_mul_const, this, integral_sin_sq]
      simp
    rw [← h3]
    exact setIntegral_congr_fun measurableSet_Ioo h2
  · exact hK.swap

end FurtherNotions.WeilPetersson
