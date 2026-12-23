import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Canon.Lemmas.Links2.HolomorphicPolygon.FieldCoordinates
import Canon.Lemmas.Links2.WhitneyPolygon.SmoothTriangle
import Canon.Published2.HolomorphicPolygon.Regular

/-!
# The measure of the disk in the coordinates of the strip

The metric with strip-like ends at the vertices of a triangle is, in the coordinates of the strip,
that of the strip with a puncture, up to bounded factors.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_endScale_le`: the factors of the two metrics.
* `Published2.Links.HolomorphicPolygon.exists_eLpNorm_endMeasure_le`: the norms of `L^p`.
* `Published2.Links.HolomorphicPolygon.aestronglyMeasurable_endMeasure_iff`,
  `Published2.Links.HolomorphicPolygon.ae_endMeasure_iff`: measurable functions and null sets.
-/

open FloerAnalysis HeegaardFloer MeasureTheory Metric Set
open Complex (equivRealProdCLM)
open scoped ENNReal NNReal Real

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon

/-- The factor of the metric with strip-like ends at the vertices of the triangle. -/
theorem endScale_triangleVertices (z : ℂ) : endScale WhitneyPolygon.triangleVertices z =
    ‖z - Complex.I‖⁻¹ + ‖z + Complex.I‖⁻¹ + ‖z + 1‖⁻¹ := by
  have h0 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I :=
    ModelDisk.coe_circlePt_pi_div_two
  have h1 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I :=
    ModelDisk.coe_circlePt_neg_pi_div_two
  have h2 : Complex.exp ((-π : ℝ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  rw [endScale, Fin.sum_univ_three]
  change ‖z - Complex.exp ((π / 2 : ℝ) * Complex.I)‖⁻¹ +
    ‖z - Complex.exp ((-(π / 2) : ℝ) * Complex.I)‖⁻¹ +
    ‖z - Complex.exp ((-π : ℝ) * Complex.I)‖⁻¹ = _
  rw [h0, h1, h2, sub_neg_eq_add, sub_neg_eq_add]

/-- The factor of the metric of the disk in the coordinate `E = exp (iπ (s + it))`. -/
theorem endScale_mul_stripRate {q : ℝ × ℝ} (hq : q ∈ openStrip) {E : ℂ}
    (hE : E = Complex.exp (π * Complex.I * equivRealProdCLM.symm q)) (h1 : E ≠ 1) :
    endScale WhitneyPolygon.triangleVertices (stripPoint q) * ‖stripRate q‖ =
      π * (1 + ‖E‖ + 2 / ‖1 - Complex.I‖ * (‖E‖ / ‖E - 1‖)) / ‖E + Complex.I‖ := by
  have hre := re_symm_mem hq
  have hI := exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le
  have h0 : E ≠ 0 := hE ▸ Complex.exp_ne_zero _
  have hr : stripRate q = 2 * π * Complex.I * E / (E + Complex.I) ^ 2 := by
    rw [stripRate, (hasDerivAt_stripMap hI).deriv, hE]
  have hz : stripPoint q = -Complex.I * (E - Complex.I) / (E + Complex.I) := by
    rw [stripPoint_eq, stripMap, hE]
  rw [← hE] at hI
  have e1 : stripPoint q - Complex.I = -(2 * Complex.I * E) / (E + Complex.I) := by
    rw [hz, eq_div_iff hI, sub_mul, div_mul_cancel₀ _ hI]
    ring
  have e2 : stripPoint q + Complex.I = -2 / (E + Complex.I) := by
    rw [hz, eq_div_iff hI, add_mul, div_mul_cancel₀ _ hI]
    linear_combination 2 * Complex.I_mul_I
  have e3 : stripPoint q + 1 = (1 - Complex.I) * (E - 1) / (E + Complex.I) := by
    rw [hz, eq_div_iff hI, add_mul, div_mul_cancel₀ _ hI]
    linear_combination Complex.I_mul_I
  have hc : (1 : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have p0 := norm_ne_zero_iff.2 h0
  have p1 := norm_ne_zero_iff.2 (sub_ne_zero.2 h1)
  have p2 := norm_ne_zero_iff.2 hI
  have p3 := norm_ne_zero_iff.2 hc
  rw [endScale_triangleVertices, e1, e2, e3, hr]
  simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  field_simp

/-- **The two metrics agree up to bounded factors.** -/
theorem exists_endScale_le : ∃ C > (0 : ℝ), ∀ q ∈ openStrip,
    endScale WhitneyPolygon.triangleVertices (stripPoint q) * ‖stripRate q‖ ≤
        C * Punctured.unscale {0} q ∧
      Punctured.unscale {0} q ≤
        C * (endScale WhitneyPolygon.triangleVertices (stripPoint q) * ‖stripRate q‖) := by
  refine ⟨16, by norm_num, fun q hq => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (π * Complex.I * equivRealProdCLM.symm q) := ⟨_, rfl⟩
  have hc : cornerExp 0 (equivRealProdCLM.symm q) = E := by simp [cornerExp, hE]
  have him : 0 < E.im := hc ▸ im_cornerExp_pos (re_symm_mem hq)
  have h1 : E ≠ 1 := fun h => by simp [h] at him
  have hU : Punctured.unscale {0} q = √(1 + (‖E‖ / ‖E - 1‖) ^ 2) := by
    rw [Punctured.unscale, puncturedDensity, Finset.sum_singleton, cornerDeriv, hc, norm_div,
      norm_sub_rev 1 E]
  have hd : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hn : 1 + ‖E‖ ^ 2 ≤ ‖E + Complex.I‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im]
    nlinarith
  have hn' : ‖E + Complex.I‖ ≤ ‖E‖ + 1 := by simpa using norm_add_le E Complex.I
  have hk : ‖E‖ ≤ ‖E - 1‖ + 1 := by simpa using norm_add_le (E - 1) 1
  have hp : 0 < ‖E - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  rw [endScale_mul_stripRate hq hE h1, hU]
  have he := norm_nonneg E
  have hn0 := norm_nonneg (E + Complex.I)
  have hd0 := norm_nonneg ((1 : ℂ) - Complex.I)
  generalize ‖(1 : ℂ) - Complex.I‖ = c at *
  generalize ‖E + Complex.I‖ = n at *
  generalize ‖E - 1‖ = b at *
  generalize ‖E‖ = e at *
  have hc1 : 1 ≤ c := by nlinarith
  have hc2 : c ≤ 2 := by nlinarith
  have hd1 : 1 ≤ 2 / c := (one_le_div (by linarith)).2 hc2
  have hd2 : 2 / c ≤ 2 := div_le_self zero_le_two hc1
  have hkb : e / b * b = e := div_mul_cancel₀ _ hp.ne'
  have hk0 : 0 ≤ e / b := by positivity
  generalize 2 / c = d at *
  generalize e / b = k at *
  have hn1 : 1 ≤ n := by nlinarith
  have hn2 : 1 + e ≤ 3 / 2 * n := by nlinarith [sq_nonneg (1 - e)]
  have hke : k * e ≤ k + e := by nlinarith
  have hU1 : 1 ≤ √(1 + k ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hUk : k ≤ √(1 + k ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hUs : √(1 + k ^ 2) ≤ 1 + k := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  generalize √(1 + k ^ 2) = U at *
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_le_four
  have hdk : d * k ≤ 2 * k := mul_le_mul_of_nonneg_right hd2 hk0
  have hdk' : k ≤ d * k := le_mul_of_one_le_left hk0 hd1
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have h : 1 + e + d * k ≤ 4 * U * n := by nlinarith
    nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have h : U * n ≤ 2 * (1 + e + d * k) := by nlinarith
    nlinarith

/-- The map of the strip to the disk is measurable. -/
theorem measurable_stripPoint : Measurable stripPoint := by
  unfold stripPoint
  exact Measurable.div (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

/-- The map of the strip to the disk is injective. -/
theorem injOn_stripPoint : InjOn stripPoint openStrip := by
  intro q hq q' hq' h
  rw [stripPoint_eq, stripPoint_eq] at h
  have h' := congrArg stripInv h
  rw [stripInv_stripMap (Ioo_subset_Icc_self (re_symm_mem hq)),
    stripInv_stripMap (Ioo_subset_Icc_self (re_symm_mem hq'))] at h'
  exact equivRealProdCLM.symm.injective h'

variable {m : ℕ}

/-- The area of the disk in the coordinates of the strip. -/
def stripEndMeasure (P : PolygonVertices m) : Measure (ℝ × ℝ) :=
  (volume.restrict openStrip).withDensity fun q =>
    ENNReal.ofReal ((endScale P (stripPoint q) * ‖stripRate q‖) ^ 2)

/-- The change of variables between the strip and the disk. -/
theorem map_stripEndMeasure (P : PolygonVertices m) :
    (stripEndMeasure P).map stripPoint = endMeasure P := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  ext s hs
  have hms : MeasurableSet (stripPoint ⁻¹' s ∩ openStrip) :=
    (measurable_stripPoint hs).inter isOpen_openStrip.measurableSet
  rw [Measure.map_apply measurable_stripPoint hs, stripEndMeasure,
    withDensity_apply _ (measurable_stripPoint hs), endMeasure, withDensity_apply _ hs,
    Measure.restrict_restrict hs, Measure.restrict_restrict (measurable_stripPoint hs),
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have himg : Complex.measurableEquivRealProd.symm ⁻¹' (s ∩ ball 0 1) =
      holoMap stripMap '' (stripPoint ⁻¹' s ∩ openStrip) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := exists_stripPoint_eq h2
      refine ⟨_, ⟨mem_preimage.2 (h4.symm ▸ h1), h3⟩, ?_⟩
      rw [holoMap, ← stripPoint_eq, h4]
      rfl
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h : Complex.measurableEquivRealProd.symm (holoMap stripMap q) = stripPoint q :=
        (stripPoint_eq q).symm
      rw [mem_preimage, h]
      exact ⟨h1, stripPoint_mem_ball h2⟩
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hms
    (f' := fun q => planeMul (stripRate q)) (fun q hq => ?_) fun q hq q' hq' h => ?_]
  · refine setLIntegral_congr_fun hms fun q _ => ?_
    have h : Complex.measurableEquivRealProd.symm (holoMap stripMap q) = stripPoint q :=
      (stripPoint_eq q).symm
    simp only [h, det_planeMul]
    rw [abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_comm]
  · have hre := re_symm_mem hq.2
    exact (hasFDerivAt_holoMap (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1.le
      hre.2.le)).differentiableAt.hasDerivAt).hasFDerivWithinAt
  · refine injOn_stripPoint hq.2 hq'.2 ?_
    rw [stripPoint_eq, stripPoint_eq]
    exact equivRealProdCLM.injective h

/-- The measures of the disk and of the strip come from one measure of the open strip. -/
theorem exists_measure_openStrip (P : PolygonVertices m) : ∃ κ : Measure openStrip,
    κ.map Subtype.val = stripEndMeasure P ∧
      κ.map (openStrip.domRestrict stripPoint) = endMeasure P := by
  have h : ((stripEndMeasure P).comap Subtype.val).map (Subtype.val : openStrip → ℝ × ℝ) =
      stripEndMeasure P := by
    rw [(MeasurableEmbedding.subtype_coe isOpen_openStrip.measurableSet).map_comap,
      Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem isOpen_openStrip.measurableSet))
  refine ⟨_, h, ?_⟩
  rw [← map_stripEndMeasure, ← congrArg (Measure.map stripPoint) h,
    Measure.map_map measurable_stripPoint measurable_subtype_coe]
  rfl

/-- The map of the open strip to the disk is a measurable embedding. -/
theorem measurableEmbedding_stripPoint : MeasurableEmbedding (openStrip.domRestrict stripPoint) :=
  ContinuousOn.measurableEmbedding isOpen_openStrip.measurableSet
    (fun _ hq => (hasFDerivAt_stripPoint hq).continuousAt.continuousWithinAt) injOn_stripPoint

/-- The two measures of the strip agree up to bounded factors. -/
theorem exists_stripEndMeasure_le : ∃ M : ℝ≥0, M ≠ 0 ∧
    stripEndMeasure WhitneyPolygon.triangleVertices ≤ (M : ℝ≥0∞) • puncturedMeasure {0} ∧
      puncturedMeasure {0} ≤ (M : ℝ≥0∞) • stripEndMeasure WhitneyPolygon.triangleVertices := by
  obtain ⟨C, hC, h⟩ := exists_endScale_le
  have hr : (volume : Measure (ℝ × ℝ)).restrict strip = volume.restrict openStrip := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_restrict_mem_interior,
      Punctured.interior_strip_eq_openStrip,
      Measure.restrict_restrict_of_subset (Punctured.interior_strip_eq_openStrip ▸
        interior_subset)]
  have hsq (q : ℝ × ℝ) : puncturedDensity {0} q = Punctured.unscale {0} q ^ 2 :=
    (Real.sq_sqrt (zero_le_one.trans (one_le_puncturedDensity _ q))).symm
  have hle {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ C * b) :
      ENNReal.ofReal (a ^ 2) ≤ (C ^ 2).toNNReal * ENNReal.ofReal (b ^ 2) := by
    change _ ≤ ENNReal.ofReal (C ^ 2) * _
    rw [← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hab 2)
  refine ⟨(C ^ 2).toNNReal, (Real.toNNReal_pos.2 (by positivity)).ne', ?_, ?_⟩ <;>
  · rw [stripEndMeasure, puncturedMeasure, hr, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem isOpen_openStrip.measurableSet] with q hq
    simp only [Pi.smul_apply, smul_eq_mul, hsq]
    first
    | exact hle (mul_nonneg (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (norm_nonneg _))
        (norm_nonneg _)) (h q hq).1
    | exact hle (Real.sqrt_nonneg _) (h q hq).2

variable {F : Type*} [NormedAddCommGroup F]

/-- **The norms of `L^p` agree up to bounded factors.** -/
theorem exists_eLpNorm_endMeasure_le (p : ℝ≥0∞) : ∃ C : ℝ≥0, ∀ f : ℂ → F,
    eLpNorm f p (endMeasure WhitneyPolygon.triangleVertices) ≤
        C * eLpNorm (f ∘ stripPoint) p (puncturedMeasure {0}) ∧
      eLpNorm (f ∘ stripPoint) p (puncturedMeasure {0}) ≤
        C * eLpNorm f p (endMeasure WhitneyPolygon.triangleVertices) := by
  obtain ⟨M, hM, h1, h2⟩ := exists_stripEndMeasure_le
  obtain ⟨κ, hκ, hκ'⟩ := exists_measure_openStrip WhitneyPolygon.triangleVertices
  have hM' : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hM
  refine ⟨M ^ (1 / p).toReal, fun f => ?_⟩
  have e : eLpNorm f p (endMeasure WhitneyPolygon.triangleVertices) =
      eLpNorm (f ∘ stripPoint) p (stripEndMeasure WhitneyPolygon.triangleVertices) := by
    rw [← hκ, ← hκ', measurableEmbedding_stripPoint.eLpNorm_map_measure,
      (MeasurableEmbedding.subtype_coe isOpen_openStrip.measurableSet).eLpNorm_map_measure]
    rfl
  rw [e, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, ← smul_eq_mul, ← smul_eq_mul,
    ← eLpNorm_smul_measure_of_ne_zero hM', ← eLpNorm_smul_measure_of_ne_zero hM']
  exact ⟨eLpNorm_mono_measure _ h1, eLpNorm_mono_measure _ h2⟩

/-- The two measures of the strip have the same null sets. -/
theorem ae_stripEndMeasure :
    ae (stripEndMeasure WhitneyPolygon.triangleVertices) = ae (puncturedMeasure {0}) := by
  obtain ⟨M, -, h1, h2⟩ := exists_stripEndMeasure_le
  exact le_antisymm (Measure.absolutelyContinuous_of_le_smul h1).ae_le
    (Measure.absolutelyContinuous_of_le_smul h2).ae_le

/-- A function on the disk is measurable exactly when it is so on the strip. -/
theorem aestronglyMeasurable_endMeasure_iff {f : ℂ → F} :
    AEStronglyMeasurable f (endMeasure WhitneyPolygon.triangleVertices) ↔
      AEStronglyMeasurable (f ∘ stripPoint) (puncturedMeasure {0}) := by
  obtain ⟨M, -, h1, h2⟩ := exists_stripEndMeasure_le
  obtain ⟨κ, hκ, hκ'⟩ := exists_measure_openStrip WhitneyPolygon.triangleVertices
  have e : AEStronglyMeasurable f (endMeasure WhitneyPolygon.triangleVertices) ↔
      AEStronglyMeasurable (f ∘ stripPoint)
        (stripEndMeasure WhitneyPolygon.triangleVertices) := by
    rw [← hκ, ← hκ', measurableEmbedding_stripPoint.aestronglyMeasurable_map_iff,
      (MeasurableEmbedding.subtype_coe
        isOpen_openStrip.measurableSet).aestronglyMeasurable_map_iff]
    rfl
  exact e.trans ⟨fun h => h.mono_ac (Measure.absolutelyContinuous_of_le_smul h2),
    fun h => h.mono_ac (Measure.absolutelyContinuous_of_le_smul h1)⟩

/-- A property holds almost everywhere on the disk exactly when it does so on the strip. -/
theorem ae_endMeasure_iff {A : ℂ → Prop} :
    (∀ᵐ z ∂endMeasure WhitneyPolygon.triangleVertices, A z) ↔
      ∀ᵐ q ∂puncturedMeasure {0}, A (stripPoint q) := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_measure_openStrip WhitneyPolygon.triangleVertices
  rw [← ae_stripEndMeasure, ← hκ, ← hκ', measurableEmbedding_stripPoint.ae_map_iff,
    (MeasurableEmbedding.subtype_coe isOpen_openStrip.measurableSet).ae_map_iff]
  rfl

end Published2.Links.HolomorphicPolygon

end
