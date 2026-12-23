/-
Transport of orientations through an operator with a kernel, for the trivial connection.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Crossing
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Canon.Lemmas.InstantonFloer.TrivialConnection.Signs

/-!
# Operators with a kernel beside the trivial connection

## Main results

* `SingularInstanton.TrivialConnection.exists_integralAgainst_eq_one`: smooth sections with compact
  support whose integral against one another is one.
* `SingularInstanton.TrivialConnection.exists_isTransportSign_neg_one`: transport through an
  operator with a kernel.
-/

open scoped Quaternion
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- There are smooth sections with compact support whose integral against one another is one. -/
theorem exists_integralAgainst_eq_one :
    ∃ u ∈ roundData.testSections, ∃ η ∈ roundData.testSections, integralAgainst η u = 1 := by
  let h : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let k : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun p => h p.1 * k p.2
  have hc : HasCompactSupport g :=
    (h.hasCompactSupport.isCompact.prod k.hasCompactSupport.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal
        (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        ((isClosed_tsupport _).prod (isClosed_tsupport _)))
  have hη : SobolevData.bumpSection g (imUnit 0, 0) ∈ roundData.testSections :=
    SobolevData.bumpSection_mem_testSections (U := Set.univ)
      (fun _ _ hx _ => mem_sphere_zero_iff_norm.2 hx)
      ((h.contDiff.comp contDiff_fst).mul (k.contDiff.comp contDiff_snd)) hc
      (fun _ _ => Set.mem_univ _) ⟨re_imUnit 0, fun _ => rfl⟩
  set w := SobolevData.bumpSection g (imUnit 0, 0)
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val with hμ
  have h1 : integralAgainst w w = (∫ t, h t ^ 2) * μ.real Set.univ := by
    rw [integralAgainst_eq, integral_congr_ae (g := fun p => h p.1 ^ 2 * 1)]
    · rw [cylinderMeasure, integral_prod_mul (fun t => h t ^ 2) fun _ => (1 : ℝ)]
      simp [hμ]
    · filter_upwards [SobolevData.ae_norm_eq_one] with p hp
      have h2 : k p.2 = 1 := k.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, ← norm_toQuaternion, hp])
      rw [SobolevData.valueAt_bumpSection g _ hp]
      simp [valueInner, g, h2, norm_smul, norm_imUnit, sq]
  have h2 : 0 < ∫ t, h t ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (h.continuous.pow 2) ?_ (fun t => sq_nonneg _) ?_
    · exact h.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (zero_pow two_ne_zero)
    · simp [h.one_of_mem_closedBall (mem_closedBall_self h.rIn_pos.le)]
  have h3 : 0 < μ.real Set.univ := by
    rw [measureReal_def, hμ, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [Measure.toSphere_apply_univ]
    simp [(measure_ball_pos _ _ one_pos).ne']
  have h4 : integralAgainst w 0 = 0 := by
    simp [integralAgainst, valueAt]
  refine ⟨0 + (integralAgainst w w)⁻¹ • w, SobolevData.add_smul_mem_testSections
    SobolevData.zero_mem_testSections hη _, w, hη, ?_⟩
  rw [SobolevData.integralAgainst_test isQuadratic_roundData hη
    SobolevData.zero_mem_testSections hη, h4, zero_add, inv_mul_cancel₀ (h1 ▸ (mul_pos h2 h3).ne')]

/-- **Transport through an operator with a kernel.**  There is a path of operators from the
linearised operator of the trivial connection, invertible for all small positive weights except at
one point where a smooth section with compact support is in the kernel, along which transport
reverses the orientation. -/
theorem exists_isTransportSign_neg_one : ∃ D : ℝ → PairPath → PairPath, D 0 = trivialOperator 0 ∧
    (∃ u ∈ roundData.testSections, u ≠ 0 ∧ D (1 / 2) u = 0) ∧
    ∀ e : Border PairPath PairPath, e.m = 0 ∧ e.n = 0 →
      roundData.IsFraming (D 0) e ∧ roundData.IsFraming (D 1) e ∧
        roundData.IsTransportSign (fun _ => D) (fun _ => e) (fun _ => e) (-1) := by
  obtain ⟨u, hu, η, hη, h1⟩ := exists_integralAgainst_eq_one
  have hq := isQuadratic_roundData
  have hb := eventually_bijOn_trivialOperator (s := 0) ⟨le_rfl, zero_le_one⟩
  have hm := fun φ hφ => trivialOperator_mem_testSections 0 (φ := φ) hφ
  have h0 : SobolevData.addRankOne (trivialOperator 0) (trivialOperator 0 u) η (-2 * 0) =
      trivialOperator 0 := by
    funext φ
    simp [SobolevData.addRankOne]
  refine ⟨fun r => SobolevData.addRankOne (trivialOperator 0) (trivialOperator 0 u) η (-2 * r),
    h0, ⟨u, hu, ?_, ?_⟩, fun e he => ⟨?_, ?_, SobolevData.isTransportSign_addRankOne hq hq hη
      (isClosable_trivialOperator 0) hm hu h1 hb he⟩⟩
  · rintro rfl
    simp [integralAgainst, valueAt] at h1
  · simp [SobolevData.addRankOne, h1]
  · dsimp only
    rw [h0]
    exact SobolevData.isFraming_of_eventually_bijOn hq hq (isClosable_trivialOperator 0) hb he
  · exact SobolevData.isFraming_of_eventually_bijOn hq hq
      ((isClosable_trivialOperator 0).addRankOne hq hq (hm u hu) hη _)
      (hb.mono fun ε hb => SobolevData.bijOn_addRankOne hq hq hη (isClosable_trivialOperator 0) hm
        hu h1 hb (by norm_num)) he

end SingularInstanton.TrivialConnection
