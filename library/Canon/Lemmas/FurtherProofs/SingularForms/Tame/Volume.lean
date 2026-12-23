/-
The volume along closed curves over the complement of a link, with bounds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Cubes
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Boxes

/-!
# Bounds of the volume along closed curves

The solid tori of a system of loops over the complement of a link carry the volume of the manifold
and the volume of the times and the parameters.  Each is bounded by the other with constants that
are powers of the size of the system.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.exists_map_loop_le`.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_restrict_volume_le`.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open SingularInstanton Set Manifold MeasureTheory Metric Module

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} [T2Space N] [BoundarylessManifold I N]
  (h : IsReading V G A₀ R F p)
include h

/-- **The volume of the solid tori** in the manifold. -/
theorem exists_map_loop_le : ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0),
    S.HasSize V G A₀ p 2 s → ∀ j : ι,
      (volume.restrict (Icc 0 (5 * Real.pi) ×ˢ closedBall (0 : Plane) 1)).map (S.loop j) ≤
        (C * s ^ n : ℝ≥0) • T.volume := by
  obtain ⟨C, n, hC⟩ := exists_density_le h 0
  obtain ⟨D, l, hD⟩ := exists_injOn_loop h
  obtain ⟨P, hP⟩ := exists_small_partition
  refine ⟨P 0 * (D + 1) ^ 3 * C, 3 * l + n, fun S s hS j => Measure.le_iff.2 fun A hA => ?_⟩
  have hq : Continuous (S.loop j) := (S.contMDiff_loop j).continuous
  have hd : finrank ℝ (ℝ × Plane) = finrank ℝ E := by
    have h1 := finrank_eq_card_basis
      ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index (S.loop j 0)))
    rw [show finrank ℝ E = _ from h1]
    simp
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- small balls
  let δ : ℝ≥0 := ((D + 1) * s ^ l)⁻¹
  have h1 : 1 ≤ (D + 1) * s ^ l :=
    one_le_mul_of_one_le_of_one_le le_add_self (one_le_pow₀ hS.one_le)
  have hδ : 0 < δ := inv_pos.2 (zero_lt_one.trans_le h1)
  obtain ⟨κ, _, c, e, hκ, he, -, hsum⟩ := hP δ hδ (inv_le_one_of_one_le₀ h1)
  have hDδ : D * s ^ l * δ ≤ 1 := by
    rw [← mul_inv_cancel₀ (zero_lt_one.trans_le h1).ne']
    gcongr
    exact le_self_add
  have hO (i : κ) : IsOpen (ball (c i) δ ∩ {z : ℝ × Plane | ‖z.2‖ < 1}) :=
    isOpen_ball.inter (isOpen_lt continuous_snd.norm continuous_const)
  choose b hb using fun i : κ => exists_box_of_injOn (T := T) (S.contMDiff_loop j) hd (hO i)
    (hD S s hS j (c i) δ hDδ) fun z hz => S.injective_mfderiv j hz.2.le
  have h2 (i : κ) : volume (S.loop j ⁻¹' A ∩ (b i).map.source) ≤
      (C * s ^ n : ℝ≥0) * T.volume A := by
    have hm : MeasurableSet (S.loop j ⁻¹' A ∩ (b i).map.source) :=
      (hq.measurable hA).inter (b i).map.open_source.measurableSet
    calc _ = ∫⁻ _ in S.loop j ⁻¹' A ∩ (b i).map.source, 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z in S.loop j ⁻¹' A ∩ (b i).map.source,
          (C * s ^ n : ℝ≥0) * ENNReal.ofReal ((b i).density z) := by
        refine setLIntegral_mono' hm fun z hz => ?_
        have h3 := (hC S s (hS.mono (by lia)) j (b i) z hz.2 (hb i ▸ hz.2).2).2
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ENNReal.one_le_ofReal]
        exact_mod_cast h3
      _ = (C * s ^ n : ℝ≥0) * T.volume (S.loop j '' (S.loop j ⁻¹' A ∩ (b i).map.source)) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          (b i).volume_image_eq hm inter_subset_right]
      _ ≤ _ := by
        gcongr
        exact image_subset_iff.2 inter_subset_left
  have h3 : S.loop j ⁻¹' A ∩ Icc 0 (5 * Real.pi) ×ˢ closedBall (0 : Plane) 1 ⊆
      univ ×ˢ sphere 0 1 ∪ ⋃ i, S.loop j ⁻¹' A ∩ (b i).map.source := by
    rintro z ⟨hzA, hz⟩
    obtain h3 | h3 := (mem_closedBall_zero_iff.1 hz.2).eq_or_lt
    · exact .inl ⟨mem_univ _, mem_sphere_zero_iff_norm.2 h3⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hsum z hz).trans_ne one_ne_zero)
      exact .inr (mem_iUnion.2 ⟨i, hzA, hb i ▸ ⟨(he i).2 (subset_tsupport _ hi), h3⟩⟩)
  have h4 : volume (univ ×ˢ sphere 0 1 : Set (ℝ × Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere, mul_zero]
  rw [Measure.map_apply hq.measurable hA, Measure.restrict_apply (hq.measurable hA)]
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
  rw [h4, zero_add]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
  have h5 : (Fintype.card κ : ℝ≥0) ≤ P 0 * ((D + 1) * s ^ l) ^ 3 := by
    rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (zero_lt_one.trans_le h1) 3)] at hκ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  gcongr
  have h6 := mul_le_mul_left h5 (C * s ^ n)
  refine (show _ ≤ ((_ : ℝ≥0) : ℝ≥0∞) from mod_cast h6).trans_eq (congrArg _ ?_)
  ring

/-- **The volume of the manifold** in a box. -/
theorem exists_restrict_volume_le : ∃ (C : ℝ≥0) (n : ℕ),
    ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0), S.HasSize V G A₀ p 1 s →
      ∀ (j : ι) (b : Box T (S.loop j)), ∀ K ⊆ b.map.source, IsCompact K → K ⊆ univ ×ˢ ball 0 1 →
        T.volume.restrict (S.loop j '' K) ≤
          (C * s ^ n : ℝ≥0) • (volume.restrict K).map (S.loop j) := by
  obtain ⟨C, n, hC⟩ := exists_density_le h 0
  refine ⟨C, n, fun S s hS j b K hK hKc hK1 => Measure.le_iff.2 fun A hA => ?_⟩
  have hq : Continuous (S.loop j) := (S.contMDiff_loop j).continuous
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hA' : MeasurableSet (K ∩ S.loop j ⁻¹' A) := hKc.measurableSet.inter (hq.measurable hA)
  rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.map_apply hq.measurable hA,
    Measure.restrict_apply (hq.measurable hA), inter_comm A, ← image_inter_preimage, inter_comm _ K,
    b.volume_image_eq hA' (inter_subset_left.trans hK)]
  refine (setLIntegral_mono' hA' fun z hz => ?_).trans (setLIntegral_const _ _).le
  have h1 := (hC S s hS j b z (hK hz.1) (mem_ball_zero_iff.1 (hK1 hz.1).2)).1 0 le_rfl
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_iteratedFDeriv_zero] at h1
  exact (ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans h1)).trans_eq
    ENNReal.ofReal_coe_nnreal

end FurtherProofs.InstantonKnot.LoopSystem
