/-
Volumes of four-orbifolds with and without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families

/-!
# Volumes without finitely many points

The metrics on a four-orbifold and on the orbifold without finitely many points are conformal.  The
factor between the lengths is continuous and bounded, and the volumes differ by its fourth power.
So null sets correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.continuous_factor`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_factor_le`: the factor.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.lintegral_comp`: integrals.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.ae_iff`: null sets.
-/

open scoped ENNReal
open Set MeasureTheory

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

/-- A map which carries a measure with a positive density to another one. -/
private theorem quasiMeasurePreserving_of_map {X X' : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] {μ : Measure X} {ν : Measure X'} {f : X' → X} (hf : Measurable f)
    {ρ : X' → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ y, 0 < ρ y)
    (h : (ν.withDensity fun y => ENNReal.ofReal (ρ y ^ 2)).map f = μ) :
    Measure.QuasiMeasurePreserving f ν μ := by
  refine ⟨hf, ?_⟩
  rw [← h]
  exact (withDensity_absolutelyContinuous' (hρ.pow_const 2).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => by simpa using (hρ0 y).ne')).map hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- Points are null sets. -/
private theorem nullSingletonClass_volume [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [I.Boundaryless] [T2Space M] (T : MetricFrame I M 4) :
    NullSingletonClass T.volume :=
  ⟨fun x => by
    have : Nonempty (Cover I M) := ⟨lift x⟩
    have h1 : InstantonKnot.IsThin T.cover {lift x} :=
      InstantonKnot.isThin_of_finite (by rw [T.cover.finrank_eq]; norm_num) (finite_singleton _)
    have h2 : Measurable (proj : Cover I M → M) := continuous_proj.measurable
    have h3 := measurableSet_singleton x
    rw [MetricFrame.volume, Measure.map_apply h2 h3, Measure.restrict_apply (h2 h3)]
    refine measure_mono_null ?_ h1.measure_eq_zero
    rintro _ ⟨hy, z, rfl⟩
    rw [mem_preimage, mem_singleton_iff, proj_lift] at hy
    exact congrArg lift hy⟩

include p

/-- The metric of `M` without the points. -/
theorem exists_stretch [I.Boundaryless] : ∃ G : T'.Stretch, ∀ y, G.toFun y = (p.factor y)⁻¹ • 1 :=
  p.isBundleMap.exists_stretch p.source_eq p.factor_pos p.matrix_mul_transpose

/-- The factor between the lengths is continuous. -/
theorem continuous_factor [I.Boundaryless] : Continuous p.factor := by
  obtain ⟨G, hG⟩ := p.exists_stretch
  have h1 (y : M') : p.factor y = √√(G.toFun y).det⁻¹ := by
    rw [hG, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow, inv_inv,
      show p.factor y ^ 4 = (p.factor y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.sqrt_sq (p.factor_pos y).le]
  rw [funext h1]
  exact (G.continuous_det.inv₀ fun y => (G.det_pos y).ne').sqrt.sqrt

/-- The factor between the lengths is bounded. -/
theorem exists_factor_le [I.Boundaryless] [Finite ι] : ∃ C, ∀ y, p.factor y ≤ C := by
  choose r hr using p.exists_factor_eq
  obtain ⟨C₁, h1⟩ := (finite_range r).bddAbove
  obtain ⟨C₂, h2⟩ := (W'.isEndSystem.isCompact_le 0).bddAbove_image p.continuous_factor.continuousOn
  refine ⟨max 1 (max C₁ C₂), fun y => ?_⟩
  by_cases hy : j y ∈ K
  · refine le_trans ?_ (le_max_right _ _)
    obtain hy' | hy' := le_or_gt (W'.time y) 0
    · exact (h2 ⟨y, hy', rfl⟩).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨k | i, z, hz, rfl⟩ := W'.isEndSystem.exists_map_eq hy'
    · have hz' : 0 < ε k * z.1 := ((W'.endAt (.inl k)).mem_source_map z).1 hz
      have h3 := W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 hz')
      exact absurd (p.time_nonpos ((p.apply_inl k z hz').subst hy))
        (not_le.2 (hz'.trans_eq h3.symm))
    · have hz' : 0 < z.1 := (one_mul z.1).subst (((W'.endAt (.inr i)).mem_source_map z).1 hz)
      have h3 : p.factor _ = _ := hr i z hz'
      have h4 : 0 < r i := pos_of_mul_pos_left (h3 ▸ p.factor_pos _) (Real.exp_pos _).le
      exact h3.trans_le ((mul_le_of_le_one_right h4.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 hz'.le))).trans (h1 ⟨i, rfl⟩))
  · have h3 := congrFun (congrFun (p.matrix_mul_transpose y) 0) 0
    rw [(p.eq_of_notMem hy).2.1, Matrix.transpose_one, mul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    exact ((pow_eq_one_iff_of_nonneg (p.factor_pos y).le two_ne_zero).1 h3.symm).trans_le
      (le_max_left _ _)

/-- For the metric of `M` the map `j` is an isometry. -/
private theorem isIsometry_stretch [I.Boundaryless] {G : T'.Stretch}
    (hG : ∀ y, G.toFun y = (p.factor y)⁻¹ • 1) : (T'.stretch G).IsIsometry T j := fun x hx => by
  obtain ⟨e, V, C, c, he⟩ := p.isBundleMap.exists_lift hx
  have h1 {y : Cover I M'} (hy : y ∈ e.source) : (T'.stretch G).cover.derivMatrix T.cover e y ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine he.toIsLift.derivMatrix_mem (fun z hz hr => ?_) hy
    have h2 : (T'.stretch G).cover.derivMatrix T.cover e z =
        (p.factor (proj z))⁻¹ • p.matrix (proj z) := by
      refine T.cover.eq_of_sum_smul_frame_eq (x := e z) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ T.cover e z i).symm.trans ?_
      have h3 : (T'.stretch G).cover.frame i z =
          ∑ l, G.toFun (proj z) i l • T'.cover.frame l z := rfl
      rw [h3, hG]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [map_smul, he.isBundleMap.mfderiv_frame i hz, Finset.smul_sum,
        (he.apply_eq hz (.inr hr)).2.1]
      simp [smul_smul]
    rw [h2]
    exact p.smul_matrix_mem _
  exact ⟨e, he.toIsLift, he.toIsLift.contMDiffOn, he.toIsLift.contMDiffOn_symm, fun y hy =>
    ⟨_, h1 hy, InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ T.cover e y⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [Finite ι]

/-- The points which are left out are a null set. -/
private theorem ae_mem_target : ∀ᵐ x ∂T.volume, x ∈ j.target := by
  have := nullSingletonClass_volume T
  filter_upwards [(countable_range q).ae_notMem T.volume] with _ hx using p.target_eq ▸ hx

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
theorem measurable_symm [MeasurableSpace M'] [BorelSpace M'] : Measurable j.symm :=
  measurable_of_measurable_on_compl_finite (range q) (finite_range q)
    (continuousOn_iff_continuous_domRestrict.1 (p.target_eq ▸ j.continuousOn_symm)).measurable

variable [MeasurableSpace M'] [BorelSpace M']

/-- **The volume with the points.** -/
theorem map_withDensity :
    (T'.volume.withDensity fun y => ENNReal.ofReal ((p.factor y ^ 2) ^ 2)).map j = T.volume := by
  obtain ⟨G, hG⟩ := p.exists_stretch
  obtain ⟨S, hS, hm, h1, -⟩ := (p.isIsometry_stretch hG).exists_regauge
  have h2 := h1.map_restrict
  rw [p.source_eq, Measure.restrict_univ, MetricFrame.volume_regauge,
    Measure.restrict_eq_self_of_ae_mem p.ae_mem_target, MetricFrame.Stretch.volume_stretch] at h2
  rw [← h2]
  congr 2
  funext y
  rw [hG, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow, inv_inv, ← pow_mul]

/-- **Integrals with and without the points.** -/
theorem lintegral_comp {f : M → ℝ≥0∞} (hf : AEMeasurable f T.volume) :
    ∫⁻ y, ENNReal.ofReal (p.factor y) ^ 4 * f (j y) ∂T'.volume = ∫⁻ x, f x ∂T.volume := by
  have h1 : Measurable fun y => ENNReal.ofReal ((p.factor y ^ 2) ^ 2) :=
    ((p.continuous_factor.measurable.pow_const 2).pow_const 2).ennreal_ofReal
  have h2 := p.map_withDensity
  rw [← h2] at hf
  rw [← h2, lintegral_map' hf p.continuous.measurable.aemeasurable]
  refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_withDensity_eq_lintegral_mul₀'
    h1.aemeasurable (hf.comp_measurable p.continuous.measurable)).symm
  rw [Pi.mul_apply, ← pow_mul, ENNReal.ofReal_pow (p.factor_pos y).le]
  rfl

/-- **The volume without the points.** -/
theorem map_symm_withDensity :
    (T.volume.withDensity fun x => ENNReal.ofReal ((p.factor (j.symm x) ^ 2)⁻¹ ^ 2)).map j.symm =
      T'.volume := by
  ext s hs
  have h1 : Measurable fun x => ENNReal.ofReal ((p.factor (j.symm x) ^ 2)⁻¹ ^ 2) :=
    (((p.continuous_factor.measurable.comp p.measurable_symm).pow_const 2).inv.pow_const 2
      ).ennreal_ofReal
  have h2 := p.measurable_symm hs
  rw [Measure.map_apply p.measurable_symm hs, withDensity_apply _ h2, ← lintegral_indicator h2,
    ← p.lintegral_comp (h1.indicator h2).aemeasurable, ← lintegral_indicator_one hs]
  refine lintegral_congr fun y => ?_
  have h3 := p.factor_pos y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem, p.symm_apply_apply, ← ENNReal.ofReal_pow h3.le,
      ← ENNReal.ofReal_mul (by positivity)]
    · rw [Pi.one_apply, ENNReal.ofReal_eq_one]
      field_simp
    · rwa [mem_preimage, p.symm_apply_apply]
  · rw [indicator_of_notMem hy, indicator_of_notMem, mul_zero]
    rwa [mem_preimage, p.symm_apply_apply]

theorem quasiMeasurePreserving : Measure.QuasiMeasurePreserving j T'.volume T.volume :=
  quasiMeasurePreserving_of_map p.continuous.measurable
    (p.continuous_factor.measurable.pow_const 2) (fun y => pow_pos (p.factor_pos y) 2)
      p.map_withDensity

theorem quasiMeasurePreserving_symm : Measure.QuasiMeasurePreserving j.symm T.volume T'.volume :=
  quasiMeasurePreserving_of_map p.measurable_symm
    ((p.continuous_factor.measurable.comp p.measurable_symm).pow_const 2).inv
      (fun _ => inv_pos.2 (pow_pos (p.factor_pos _) 2)) p.map_symm_withDensity

/-- **Null sets correspond.** -/
theorem ae_iff (s : M → Prop) : (∀ᵐ y ∂T'.volume, s (j y)) ↔ ∀ᵐ x ∂T.volume, s x := by
  refine ⟨fun h => ?_, p.quasiMeasurePreserving.ae⟩
  filter_upwards [p.quasiMeasurePreserving_symm.ae h, p.ae_mem_target] with _ hx hx'
  rwa [j.right_inv hx'] at hx

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
