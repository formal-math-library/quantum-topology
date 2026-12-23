/-
Examples of sections in the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.Instanton
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderSpaces
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings

/-!
# Examples for the weighted Sobolev spaces

Smooth sections with compact support lie in all the weighted spaces, and the closure of a closable
operator has on them the values of the operator.  A section `h(t) θ` over the round sphere lies in
the space of weight `ε` when `exp(ε t) h` is square integrable.

## Main results

* `SingularInstanton.SobolevData.extend_toClass`: the closure of an operator on smooth sections.
* `SingularInstanton.toClass_theta_mem_values_iff`: the sections `h(t) θ` over the round sphere.
-/

open scoped Quaternion ContDiff ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- Smooth sections with compact support lie in all the weighted spaces. -/
theorem IsQuadratic.toClass_mem (h : S.IsQuadratic N) (ε : ℝ) {φ : PairPath}
    (hφ : φ ∈ S.testSections) : toClass φ ∈ S.squareIntegrable N ε := by
  have hm := aestronglyMeasurable_of_test hφ
  have hv := coeFn_toClass hm
  refine ⟨?_, ?_⟩
  · filter_upwards [hv] with p hp
    rw [hp]
    exact ⟨(hφ.2.2.1 _ _).1, (hφ.2.2.1 _ _).2, valueAt_eq_zero_of_test hφ⟩
  · obtain ⟨K, hK, hKS, h0, C, hC⟩ := exists_norm_valueAt_le hφ
    obtain ⟨_, _, B, hB⟩ := h.bounds K hK hKS
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
      (f := fun q : ℝ × ℍ[ℝ] => Real.exp (2 * ε * q.1)) (by fun_prop)
    have hK' := isCompact_preimage hK
    set K' := {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K}
    rw [normSq_eq]
    refine lt_of_le_of_lt (b := ∫⁻ _ in K', ENNReal.ofReal (A * (|B| * C ^ 2)) ∂cylinderMeasure) ?_
      ?_
    · rw [← lintegral_indicator hK'.measurableSet]
      refine lintegral_mono_ae ?_
      filter_upwards [hv, hC] with p h1 h2
      have e : S.energy N (ofClass (toClass φ)) p = S.energy N φ p :=
        h.congr (by rw [valueAt_ofClass, h1])
      by_cases hp : p ∈ K'
      · rw [Set.indicator_of_mem hp, e]
        refine ENNReal.ofReal_le_ofReal ?_
        have a1 := hA _ hp
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at a1
        have a2 := (hB φ p hp).2
        have a3 : ‖valueAt φ p‖ ≤ C := by
          rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h2
          simpa using h2
        have a4 : S.energy N φ p ≤ |B| * C ^ 2 :=
          a2.trans (mul_le_mul (le_abs_self B) (by gcongr) (by positivity) (abs_nonneg _))
        refine (mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le).trans ?_
        exact mul_le_mul_of_nonneg_right a1 (by positivity)
      · rw [Set.indicator_of_notMem hp, e, h.congr (w := 0) (h0 p hp), h.zero, mul_zero,
          ENNReal.ofReal_zero]
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'.measure_lt_top

/-- The closure of a closable operator that carries smooth sections with compact support to such
sections has the values of the operator there. -/
theorem extend_toClass {D : PairPath → PairPath} (hN : S.IsQuadratic S.norm)
    (hV : S.IsQuadratic S.valueNorm) (hD : S.IsClosable D)
    (hm : ∀ φ ∈ S.testSections, D φ ∈ S.testSections) (ε : ℝ) {φ : PairPath}
    (hφ : φ ∈ S.testSections) :
    toClass φ ∈ S.domain D ε ∧ S.extend D ε (toClass φ) = toClass (D φ) := by
  have h : S.IsImage D ε (toClass φ) (toClass (D φ)) :=
    ⟨hN.toClass_mem ε hφ, hV.toClass_mem ε (hm φ hφ), fun _ => φ, fun _ => hφ,
      by simp [hN.normSq_zero], by simp [hV.normSq_zero]⟩
  exact ⟨⟨_, h⟩, extend_eq hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε) h⟩

end SobolevData

/-- The measure of a cylinder over an interval of times. -/
theorem lintegral_cylinderMeasure_fst {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂cylinderMeasure = (∫⁻ t, f t) *
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ := by
  rw [cylinderMeasure, lintegral_prod (fun p => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const]
  rw [lintegral_mul_const _ hf, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ]

/-- Over the round sphere the section `h(t) θ` lies in the space of weight `ε` exactly when
`exp(ε t) h` is square integrable. -/
theorem toClass_theta_mem_values_iff {h : ℝ → ℝ} (hh : Measurable h) (ε : ℝ) :
    toClass (fun t => restrict (sphere 0 1) (thetaPair (h t))) ∈
        (cylinderData (sphere 0 1) 1).values ε ↔
      ∫⁻ t, ENNReal.ofReal (3 * Real.exp (2 * ε * t) * h t ^ 2) < ⊤ := by
  set u : PairPath := fun t => restrict (sphere 0 1) (thetaPair (h t)) with hu
  have hval : ∀ᵐ p ∂cylinderMeasure, valueAt u p = (0, fun a => h p.1 • imUnit a) := by
    filter_upwards [SobolevData.ae_norm_eq_one] with p hp
    refine Prod.ext (congrFun (restrict_thetaPair_fst _ _) _) (funext fun a => ?_)
    exact restrict_thetaPair_snd_of_mem _ a (mem_sphere_zero_iff_norm.2 hp)
  have hm : AEStronglyMeasurable (valueAt u) cylinderMeasure := by
    have hc : Continuous fun r : ℝ => ((0 : ℍ[ℝ]), fun a : Fin 3 => r • imUnit a) := by fun_prop
    exact (hc.comp_stronglyMeasurable
      (hh.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable.congr
        (hval.mono fun p hp => hp.symm)
  have hc := coeFn_toClass hm
  have hn : (cylinderData (sphere 0 1) 1).normSq (cylinderData (sphere 0 1) 1).valueNorm ε
      (toClass u) = (∫⁻ t, ENNReal.ofReal (3 * Real.exp (2 * ε * t) * h t ^ 2)) *
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ := by
    rw [← lintegral_cylinderMeasure_fst (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hval, hc] with p h1 h2
    have e : pairNorm 1 (ofClass (toClass u) p.1) (toQuaternion p.2) =
        pairNorm 1 (thetaPair (h p.1)) (toQuaternion p.2) := by
      have e1 := valueAt_ofClass (toClass u) p
      rw [h2, h1] at e1
      rw [pairNorm_eq, pairNorm_eq]
      exact congrArg (fun z => Real.sqrt (valueForm 1 (toQuaternion p.2) z)) e1
    show ENNReal.ofReal (Real.exp (2 * ε * p.1) * Real.sqrt (1 : Matrix (Fin 3) (Fin 3) ℝ).det *
      pairNorm 1 (ofClass (toClass u) p.1) (toQuaternion p.2) ^ 2) = _
    rw [e, pairNorm_one_thetaPair, Matrix.det_one, Real.sqrt_one, mul_pow, Real.sq_sqrt (by simp),
      sq_abs]
    congr 1
    ring
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    simp [(measure_ball_pos _ _ one_pos).ne']
  constructor
  · rintro ⟨-, h2⟩
    rw [hn] at h2
    by_contra h3
    rw [not_lt, top_le_iff] at h3
    rw [h3, ENNReal.top_mul hpos] at h2
    exact h2.ne rfl
  · intro h2
    refine ⟨?_, by rw [hn]; exact ENNReal.mul_lt_top h2 hfin.lt_top⟩
    filter_upwards [hval, hc, SobolevData.ae_norm_eq_one] with p h3 h4 h5
    rw [h4, h3]
    exact ⟨rfl, fun a => by simp [re_imUnit], fun h => (h (mem_sphere_zero_iff_norm.2 h5)).elim⟩

end SingularInstanton
