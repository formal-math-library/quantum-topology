/-
The area measure of the sphere in stereographic coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The area of the sphere in stereographic coordinates

The inverse stereographic projection maps the plane with the density `4 / (1 + |w|²)²` to the unit
sphere of `ℝ³` with its area measure.

* `Published2.Stereographic.spherePoint w`: the point of the unit sphere over the complex number
  `w`.
* `Published2.Stereographic.toSphere_eq_map`: the statement about the measures.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

noncomputable section

namespace Published2.Stereographic

/-- The map `(a, b, r) ↦ r (2 a, 2 b, a² + b² - 1)`, which sends the vertical lines to the rays from
the origin. -/
private def coneMap (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * v 2 * v 0, 2 * v 2 * v 1, v 2 * (v 0 ^ 2 + v 1 ^ 2 - 1)]

/-- Its derivative. -/
private def coneDeriv (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![2 * v 2, 0, 2 * v 0; 0, 2 * v 2, 2 * v 1;
    2 * v 2 * v 0, 2 * v 2 * v 1, v 0 ^ 2 + v 1 ^ 2 - 1])

private theorem hasFDerivAt_coneMap (v : Fin 3 → ℝ) : HasFDerivAt coneMap (coneDeriv v) v := by
  have h (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) i v
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (((h 2).const_mul 2).mul (h 0)).congr_fderiv ?_
    ext w
    simp [coneDeriv, dotProduct, Fin.sum_univ_succ]
    ring
  · refine (((h 2).const_mul 2).mul (h 1)).congr_fderiv ?_
    ext w
    simp [coneDeriv, dotProduct, Fin.sum_univ_succ]
    ring
  · refine ((h 2).mul ((((h 0).pow 2).add ((h 1).pow 2)).sub_const 1)).congr_fderiv ?_
    ext w
    simp [coneDeriv, dotProduct, Fin.sum_univ_succ]
    ring

private theorem det_coneDeriv (v : Fin 3 → ℝ) :
    (coneDeriv v).det = -(4 * v 2 ^ 2 * (1 + v 0 ^ 2 + v 1 ^ 2)) := by
  rw [coneDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_fin_three]
  simp
  ring

private theorem injOn_coneMap : InjOn coneMap {v | 0 < v 2} := by
  intro v hv w hw h
  have h0 : 2 * v 2 * v 0 = 2 * w 2 * w 0 := congrFun h 0
  have h1 : 2 * v 2 * v 1 = 2 * w 2 * w 1 := congrFun h 1
  have h2 : v 2 * (v 0 ^ 2 + v 1 ^ 2 - 1) = w 2 * (w 0 ^ 2 + w 1 ^ 2 - 1) := congrFun h 2
  have hv' : 0 < v 2 := hv
  have hw' : 0 < w 2 := hw
  have h3 : v 2 * (v 0 ^ 2 + v 1 ^ 2 + 1) = w 2 * (w 0 ^ 2 + w 1 ^ 2 + 1) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    linear_combination (2 * v 2 * v 0 + 2 * w 2 * w 0) * h0 + (2 * v 2 * v 1 + 2 * w 2 * w 1) * h1 +
      (v 2 * (v 0 ^ 2 + v 1 ^ 2 - 1) + w 2 * (w 0 ^ 2 + w 1 ^ 2 - 1)) * h2
  have h4 : v 2 = w 2 := by linear_combination (h3 - h2) / 2
  rw [h4] at h0 h1
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (by positivity) h0
  · exact mul_left_cancel₀ (by positivity) h1
  · exact h4

/-- A complex and a real number as a vector of `ℝ³`. -/
private def coordinates (x : ℂ × ℝ) : Fin 3 → ℝ := ![x.1.re, x.1.im, x.2]

private theorem measurePreserving_coordinates : MeasurePreserving coordinates := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
    (((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℝ))))
  have e : coordinates = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm ∘
      Prod.map id Complex.measurableEquivPi ∘ Prod.swap := by
    ext x i
    fin_cases i <;> rfl
  rw [e]
  exact h

private theorem setLIntegral_radius {c : ℝ} (hc : 0 < c) :
    ∫⁻ r in Ioo 0 c⁻¹, ENNReal.ofReal (4 * r ^ 2 * c) = ENNReal.ofReal (4 / c ^ 2 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    norm_num
    field_simp
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact ae_of_all _ fun r => by positivity

/-- The inverse of the stereographic projection from the north pole `(0, 0, 1)`: the complex number
`w` is sent to the point `(2 Re w, 2 Im w, |w|² - 1) / (1 + |w|²)` of the unit sphere of `ℝ³`. -/
def spherePoint (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[2 * w.re / (1 + Complex.normSq w), 2 * w.im / (1 + Complex.normSq w),
    (Complex.normSq w - 1) / (1 + Complex.normSq w)], by
    have h : 1 + Complex.normSq w ≠ 0 := by positivity [Complex.normSq_nonneg w]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ]
    field_simp
    rw [Complex.normSq_apply]
    ring⟩

private theorem sum_sq_eq_one (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ξ.1 0 ^ 2 + ξ.1 1 ^ 2 + ξ.1 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq ξ.1
  rw [mem_sphere_zero_iff_norm.1 ξ.2] at this
  simpa [Fin.sum_univ_succ, ← add_assoc] using this.symm

private theorem one_add_normSq {ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : ξ.1 2 ≠ 1) :
    1 + Complex.normSq ⟨ξ.1 0 / (1 - ξ.1 2), ξ.1 1 / (1 - ξ.1 2)⟩ = 2 / (1 - ξ.1 2) := by
  have h2 : 1 - ξ.1 2 ≠ 0 := sub_ne_zero.2 h.symm
  rw [Complex.normSq_mk]
  field_simp
  linear_combination sum_sq_eq_one ξ

/-- Every point other than the north pole is the image of its stereographic projection. -/
theorem spherePoint_eq {ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : ξ.1 2 ≠ 1) :
    spherePoint ⟨ξ.1 0 / (1 - ξ.1 2), ξ.1 1 / (1 - ξ.1 2)⟩ = ξ := by
  have h2 : 1 - ξ.1 2 ≠ 0 := sub_ne_zero.2 h.symm
  have h3 := one_add_normSq h
  ext i
  fin_cases i
  · change 2 * (ξ.1 0 / (1 - ξ.1 2)) / (1 + Complex.normSq _) = ξ.1 0
    rw [h3]
    field_simp
  · change 2 * (ξ.1 1 / (1 - ξ.1 2)) / (1 + Complex.normSq _) = ξ.1 1
    rw [h3]
    field_simp
  · change (Complex.normSq _ - 1) / (1 + Complex.normSq _) = ξ.1 2
    rw [h3, eq_sub_of_add_eq' h3]
    field_simp
    ring

/-- The inverse of the stereographic projection is continuous. -/
theorem continuous_spherePoint : Continuous spherePoint := by
  have h (w : ℂ) : 1 + Complex.normSq w ≠ 0 := by positivity [Complex.normSq_nonneg w]
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact (continuous_const.mul Complex.continuous_re).div
      (continuous_const.add Complex.continuous_normSq) h
  · exact (continuous_const.mul Complex.continuous_im).div
      (continuous_const.add Complex.continuous_normSq) h
  · exact (Complex.continuous_normSq.sub continuous_const).div
      (continuous_const.add Complex.continuous_normSq) h

/-- The area of a set of points of the unit sphere, in stereographic coordinates. -/
theorem toSphere_apply {s : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere s =
      ∫⁻ w in spherePoint ⁻¹' s, ENNReal.ofReal (4 / (1 + Complex.normSq w) ^ 2) := by
  have hp (w : ℂ) : 0 < 1 + Complex.normSq w := by positivity [Complex.normSq_nonneg w]
  set T := spherePoint ⁻¹' s
  have hT : MeasurableSet T := continuous_spherePoint.measurable hs
  let z (v : Fin 3 → ℝ) : ℂ := v 0 + v 1 * Complex.I
  have hz : Continuous z := by fun_prop
  set A : Set (Fin 3 → ℝ) := {v | z v ∈ T ∧ v 2 ∈ Ioo 0 (1 + Complex.normSq (z v))⁻¹}
  have hA : MeasurableSet A :=
    (hz.measurable hT).inter ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
      (measurableSet_lt (measurable_pi_apply 2) ((continuous_const.add
        (Complex.continuous_normSq.comp hz)).inv₀ fun v => (hp _).ne').measurable))
  have h1 : volume (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (EuclideanSpace ℝ (Fin 3)))) =
      volume (coneMap '' A) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    refine le_antisymm ?_ (measure_mono ?_)
    · refine (measure_mono (t := coneMap '' A ∪ {v | v 0 = 0}) ?_).trans
        ((measure_union_le _ _).trans_eq ?_)
      · rintro v ⟨t, ht, _, ⟨ξ, hξ, rfl⟩, hv⟩
        obtain rfl : t • (ξ.1).ofLp = v := congrArg WithLp.ofLp hv
        by_cases h : ξ.1 2 = 1
        · right
          have h1 := sum_sq_eq_one ξ
          rw [h] at h1
          have h2 : ξ.1 0 = 0 := by nlinarith [sq_nonneg (ξ.1 0), sq_nonneg (ξ.1 1)]
          exact mul_eq_zero_of_right t h2
        · left
          have h1 : 0 < 1 - ξ.1 2 := by
            have := sum_sq_eq_one ξ
            exact sub_pos.2 (lt_of_le_of_ne (by nlinarith [sq_nonneg (ξ.1 0), sq_nonneg (ξ.1 1)]) h)
          have hw := one_add_normSq h
          have hξ' := spherePoint_eq h
          set w : ℂ := ⟨ξ.1 0 / (1 - ξ.1 2), ξ.1 1 / (1 - ξ.1 2)⟩
          have hzw : z ![w.re, w.im, t * (1 - ξ.1 2) / 2] = w := Complex.re_add_im w
          refine ⟨![w.re, w.im, t * (1 - ξ.1 2) / 2], ⟨?_, ?_, ?_⟩, ?_⟩
          · rw [hzw]
            change spherePoint w ∈ s
            rwa [hξ']
          · change 0 < t * (1 - ξ.1 2) / 2
            have := ht.1
            positivity
          · change t * (1 - ξ.1 2) / 2 < _
            rw [hzw, hw, inv_div]
            have := mul_lt_of_lt_one_left h1 ht.2
            linarith
          · have hs : w.re ^ 2 + w.im ^ 2 = 2 / (1 - ξ.1 2) - 1 := by
              rw [← hw, Complex.normSq_apply]
              ring
            ext i
            fin_cases i
            · change 2 * (t * (1 - ξ.1 2) / 2) * (ξ.1 0 / (1 - ξ.1 2)) = t * ξ.1 0
              field_simp
            · change 2 * (t * (1 - ξ.1 2) / 2) * (ξ.1 1 / (1 - ξ.1 2)) = t * ξ.1 1
              field_simp
            · change t * (1 - ξ.1 2) / 2 * (w.re ^ 2 + w.im ^ 2 - 1) = t * ξ.1 2
              rw [hs]
              field_simp
              ring
      · rw [volume_pi, Measure.pi_hyperplane, add_zero]
    · rintro _ ⟨v, ⟨hv, hr⟩, rfl⟩
      refine ⟨v 2 * (1 + Complex.normSq (z v)), ⟨mul_pos hr.1 (hp _), ?_⟩, _, ⟨_, hv, rfl⟩, ?_⟩
      · rw [← lt_div_iff₀ (hp _), one_div]
        exact hr.2
      have h0 := (hp (z v)).ne'
      have hre : (z v).re = v 0 := by simp [z]
      have him : (z v).im = v 1 := by simp [z]
      have hn : Complex.normSq (z v) = v 0 ^ 2 + v 1 ^ 2 := Complex.normSq_add_mul_I _ _
      ext i
      fin_cases i
      · change v 2 * (1 + Complex.normSq (z v)) * (2 * (z v).re / _) = 2 * v 2 * v 0
        rw [hre]
        field_simp
      · change v 2 * (1 + Complex.normSq (z v)) * (2 * (z v).im / _) = 2 * v 2 * v 1
        rw [him]
        field_simp
      · change v 2 * (1 + Complex.normSq (z v)) * ((Complex.normSq (z v) - 1) / _) =
          v 2 * (v 0 ^ 2 + v 1 ^ 2 - 1)
        rw [hn] at h0 ⊢
        field_simp
  have h2 : volume (coneMap '' A) =
      ∫⁻ w in T, ENNReal.ofReal (4 / (1 + Complex.normSq w) ^ 2 / 3) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
      (fun v _ => (hasFDerivAt_coneMap v).hasFDerivWithinAt)
      (injOn_coneMap.mono fun v hv => hv.2.1)]
    have hg : Measurable fun v : Fin 3 → ℝ =>
        ENNReal.ofReal (4 * v 2 ^ 2 * (1 + v 0 ^ 2 + v 1 ^ 2)) := by fun_prop
    have hd (v : Fin 3 → ℝ) : |(coneDeriv v).det| = 4 * v 2 ^ 2 * (1 + v 0 ^ 2 + v 1 ^ 2) := by
      rw [det_coneDeriv, abs_neg, abs_of_nonneg (by positivity)]
    simp only [hd]
    rw [← measurePreserving_coordinates.setLIntegral_comp_preimage hA hg,
      ← lintegral_indicator (measurePreserving_coordinates.measurable hA), Measure.volume_eq_prod,
      lintegral_prod _ ?_, ← lintegral_indicator hT]
    · have hzw (w : ℂ) (r : ℝ) : z (coordinates (w, r)) = w := Complex.re_add_im w
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ T
      · rw [indicator_of_mem hw, ← setLIntegral_radius (hp w),
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun r => ?_
        have hr : (w, r) ∈ coordinates ⁻¹' A ↔ r ∈ Ioo 0 (1 + Complex.normSq w)⁻¹ := by
          change z (coordinates (w, r)) ∈ T ∧
            r ∈ Ioo 0 (1 + Complex.normSq (z (coordinates (w, r))))⁻¹ ↔ _
          rw [hzw]
          exact and_iff_right hw
        by_cases h : r ∈ Ioo 0 (1 + Complex.normSq w)⁻¹
        · rw [indicator_of_mem h, indicator_of_mem (hr.2 h), Complex.normSq_apply]
          congr 1
          change 4 * r ^ 2 * (1 + w.re ^ 2 + w.im ^ 2) = _
          ring
        · rw [indicator_of_notMem h, indicator_of_notMem (hr.not.2 h)]
      · rw [indicator_of_notMem hw]
        refine (lintegral_congr fun r => indicator_of_notMem (fun h => hw ?_) _).trans
          lintegral_zero
        rw [← hzw w r]
        exact h.1
    · exact ((hg.comp measurePreserving_coordinates.measurable).indicator
        (measurePreserving_coordinates.measurable hA)).aemeasurable
  rw [Measure.toSphere_apply' _ hs, h1, h2, finrank_euclideanSpace_fin,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top 3)]
  refine lintegral_congr fun w => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- **The area measure of the unit sphere** is the image of the measure with the density
`4 / (1 + |w|²)²` on the plane. -/
theorem toSphere_eq_map : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
    (volume.withDensity fun w : ℂ => ENNReal.ofReal (4 / (1 + Complex.normSq w) ^ 2)).map
      spherePoint := by
  ext s hs
  rw [toSphere_apply hs, Measure.map_apply continuous_spherePoint.measurable hs,
    withDensity_apply _ (continuous_spherePoint.measurable hs)]

end Published2.Stereographic
