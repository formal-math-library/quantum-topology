/-
Volumes and integrals under identifications of Riemannian orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume

/-!
# Volumes under identifications of orbifolds

An identification of open sets of two Riemannian orbifolds preserves the volume, also if they have
different model spaces, as a cylinder `ℝ × Y` and an orbifold with an end.  So integrals and
Lebesgue spaces are carried along.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.map_restrict`: the volumes agree.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.memLp_indicator_comp`: functions in
  Lebesgue spaces.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.carryLp`: the map of the spaces of square
  integrable functions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] [MeasurableSpace X'] [BorelSpace X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X'] [BorelSpace X'] in
/-- Lifts carry the volume of the manifold to the volume of the manifold. -/
private theorem IsLift.map_restrict {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    (h : T'.IsLift T j x e) {W : Set (Cover I' X')} (hW : IsOpen W) (hWe : W ⊆ e.source) :
    (T'.cover.volume.restrict W).map e = T.cover.volume.restrict (e '' W) := by
  have h1 : T'.cover.IsIdentification T.cover
      (e.restrOpen (W ∩ regular) (hW.inter isOpen_regular)) :=
    ⟨h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left,
      fun i y hy => h.mfderiv_frame i hy.1 (.inr hy.2.2)⟩
  have h2 : (e.source ∩ (W ∩ regular) : Set (Cover I' X')) =ᵐ[T'.cover.volume] W := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 T'.volume_cover_compl_regular] with y hy
    exact ⟨fun h => h.2.1, fun h => ⟨hWe h, h, not_not.1 hy⟩⟩
  have h3 : (e.target ∩ e.symm ⁻¹' (W ∩ regular) : Set (Cover I X)) =ᵐ[T.cover.volume]
      (e '' W : Set (Cover I X)) := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
    refine ⟨fun h => ⟨e.symm y, h.2.1, e.right_inv h.1⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    refine ⟨e.map_source (hWe hu), ?_⟩
    rw [mem_preimage, e.left_inv (hWe hu)]
    exact ⟨hu, (h.mem_regular_iff (hWe hu)).1 (not_not.1 hy)⟩
  rw [← Measure.restrict_congr_set h2, ← Measure.restrict_congr_set h3]
  exact h1.map_restrict

/-- Near each point the volumes agree. -/
private theorem IsIdentification.exists_map_restrict (h : T'.IsIdentification T j) {x : X'}
    (hx : x ∈ j.source) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ j.source ∧
      (T'.volume.restrict U).map j = T.volume.restrict (j '' U) := by
  obtain ⟨e, he⟩ := h x hx
  obtain ⟨W, s, hxW, hWe, hW⟩ := exists_isUniformized_subset
    (e.open_source.mem_nhds he.lift_mem_source)
  have hU := isOpenMap_proj W hW.isOpen
  have hUj : proj '' W ⊆ j.source := image_subset_iff.2 fun u hu => he.proj_mem_source (hWe hu)
  refine ⟨proj '' W, hU, ⟨_, hxW, proj_lift x⟩, hUj, ?_⟩
  have h1 : proj '' (e '' W) = j '' (proj '' W) := by
    rw [image_image, image_image]
    exact image_congr fun u hu => he.proj_apply (hWe hu)
  have h2 := T.map_restrict_of_encard_eq (W := e '' W) (k := s.card)
    (e.isOpen_image_of_subset_source hW.isOpen hWe) (by
      rintro _ ⟨u, hu, rfl⟩ hu'
      have h3 : e '' W ∩ proj ⁻¹' {proj (e u)} = e '' (W ∩ proj ⁻¹' {proj u}) := by
        ext y
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hy⟩
          refine ⟨w, ⟨hw, j.injOn (hUj ⟨w, hw, rfl⟩) (hUj ⟨u, hu, rfl⟩) ?_⟩, rfl⟩
          rw [← he.proj_apply (hWe hw), ← he.proj_apply (hWe hu)]
          exact hy
        · rintro ⟨w, ⟨hw, hwu⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          rw [mem_preimage, he.proj_apply (hWe hw), he.proj_apply (hWe hu)]
          exact congrArg j hwu
      rw [h3, (e.injOn.mono (inter_subset_left.trans hWe)).encard_image]
      exact hW.encard_eq hu ((he.mem_regular_iff (hWe hu)).1 hu'))
  have h4 : ((T'.cover.volume.restrict W).map proj).map j =
      (T.cover.volume.restrict (e '' W)).map proj := by
    have h5 : AEMeasurable j ((T'.cover.volume.restrict W).map proj) := by
      rw [T'.map_restrict_of_isUniformized hW]
      exact ((j.continuousOn.mono hUj).aemeasurable hU.measurableSet).smul_measure _
    have h6 : AEMeasurable e (T'.cover.volume.restrict W) :=
      (e.continuousOn.mono hWe).aemeasurable hW.isOpen.measurableSet
    rw [AEMeasurable.map_map_of_aemeasurable h5 continuous_proj.aemeasurable,
      ← he.map_restrict hW.isOpen hWe,
      AEMeasurable.map_map_of_aemeasurable continuous_proj.aemeasurable h6]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hW.isOpen.measurableSet] with u hu
      using (he.proj_apply (hWe hu)).symm
  obtain ⟨m, hm, -⟩ := hW.surjOn hxW ⟨hxW, rfl⟩
  have h5 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm))
    (ENNReal.natCast_ne_top s.card)
  rw [T'.map_restrict_of_isUniformized hW, h2, h1, Measure.map_smul] at h4
  rw [← one_smul ℝ≥0∞ (Measure.map j _), ← h5, mul_smul, h4, ← mul_smul, h5, one_smul]

namespace IsIdentification

/-- **The volumes agree.** -/
theorem map_restrict (h : T'.IsIdentification T j) :
    (T'.volume.restrict j.source).map j = T.volume.restrict j.target := by
  have := secondCountableTopology_quotient I X
  have hm : AEMeasurable j (T'.volume.restrict j.source) :=
    j.continuousOn.aemeasurable j.open_source.measurableSet
  have h1 {U : Set X'} (hU : U ⊆ j.source) (hU' : IsOpen U) :
      ((T'.volume.restrict j.source).map j).restrict (j '' U) = (T'.volume.restrict U).map j := by
    have h2 : j ⁻¹' (j '' U) ∩ j.source = U := by
      refine subset_antisymm ?_ fun x hx => ⟨mem_image_of_mem j hx, hU hx⟩
      rintro x ⟨⟨y, hy, hyx⟩, hx⟩
      rwa [← j.injOn (hU hy) hx hyx]
    rw [Measure.restrict_map_of_aemeasurable hm
      (j.isOpen_image_of_subset_source hU' hU).measurableSet,
      Measure.restrict_restrict' j.open_source.measurableSet, h2]
  choose U hU hxU hUj hUm using fun x : j.source => h.exists_map_restrict x.2
  have hV (x : j.source) := j.isOpen_image_of_subset_source (hU x) (hUj x)
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable _ hV
  have h3 : ⋃ x ∈ S, j '' U x = j.target := by
    rw [hSU, ← j.image_source_eq_target]
    refine subset_antisymm (iUnion_subset fun x => image_mono (hUj x)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_image_of_mem j (hxU ⟨x, hx⟩)⟩
  rw [← h1 subset_rfl j.open_source, j.image_source_eq_target, ← h3]
  refine (Measure.restrict_biUnion_congr hS).2 fun x _ => ?_
  rw [h1 (hUj x) (hU x), hUm]

variable {W : Type*}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [I'.Boundaryless] in
theorem aemeasurable (_ : T'.IsIdentification T j) :
    AEMeasurable j (T'.volume.restrict j.source) :=
  j.continuousOn.aemeasurable j.open_source.measurableSet

/-- What holds almost everywhere on `X` holds almost everywhere on the source. -/
theorem ae_comp (h : T'.IsIdentification T j) {p : X → Prop} (hp : ∀ᵐ y ∂T.volume, p y) :
    ∀ᵐ x ∂T'.volume, x ∈ j.source → p (j x) := by
  have h' : ∀ᵐ y ∂(T'.volume.restrict j.source).map j, p y := by
    rw [h.map_restrict]
    exact ae_restrict_of_ae hp
  exact (ae_restrict_iff' j.open_source.measurableSet).1 (ae_of_ae_map h.aemeasurable h')

/-- The integral over the source of a function carried along. -/
theorem lintegral_comp (h : T'.IsIdentification T j) {f : X → ℝ≥0∞} (hf : AEMeasurable f T.volume) :
    ∫⁻ x in j.source, f (j x) ∂T'.volume = ∫⁻ y in j.target, f y ∂T.volume := by
  rw [← h.map_restrict, lintegral_map' (by rw [h.map_restrict]; exact hf.restrict) h.aemeasurable]

variable [NormedAddCommGroup W] {p : ℝ≥0∞} {f : X → W}

/-- The integral over the source of a function carried along. -/
theorem integral_comp [NormedSpace ℝ W] (h : T'.IsIdentification T j)
    (hf : AEStronglyMeasurable f T.volume) :
    ∫ x in j.source, f (j x) ∂T'.volume = ∫ y in j.target, f y ∂T.volume := by
  rw [← h.map_restrict, integral_map h.aemeasurable (by rw [h.map_restrict]; exact hf.restrict)]

/-- Lebesgue norms of functions carried to the source and extended by zero. -/
theorem eLpNorm_indicator_comp (h : T'.IsIdentification T j)
    (hf : AEStronglyMeasurable f T.volume) :
    eLpNorm (j.source.indicator (f ∘ j)) p T'.volume =
      eLpNorm (j.target.indicator f) p T.volume := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_source.measurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict j.open_target.measurableSet, ← h.map_restrict,
    eLpNorm_map_measure (by rw [h.map_restrict]; exact hf.restrict) h.aemeasurable]

/-- Functions in a Lebesgue space carried to the source and extended by zero. -/
theorem memLp_indicator_comp (h : T'.IsIdentification T j) (hf : MemLp f p T.volume) :
    MemLp (j.source.indicator (f ∘ j)) p T'.volume := by
  have hr : MemLp f p ((T'.volume.restrict j.source).map j) := by
    rw [h.map_restrict]
    exact hf.restrict _
  exact (memLp_indicator_iff_restrict j.open_source.measurableSet).2 (hr.comp_of_map h.aemeasurable)

private theorem norm_toLp_indicator_comp_le (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    ‖(h.memLp_indicator_comp (Lp.memLp f)).toLp‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp.norm_toLp, Lp.norm_def, h.eLpNorm_indicator_comp (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f)

variable [NormedSpace ℝ W]

variable (W) in
/-- **Square integrable functions carried to the source** and extended by zero. -/
def carryLp (h : T'.IsIdentification T j) : Lp W 2 T.volume →L[ℝ] Lp W 2 T'.volume :=
  LinearMap.mkContinuous
    { toFun f := (h.memLp_indicator_comp (Lp.memLp f)).toLp
      map_add' f g := by
        refine (MemLp.toLp_congr _ ((h.memLp_indicator_comp (Lp.memLp f)).add
          (h.memLp_indicator_comp (Lp.memLp g))) ?_).trans (MemLp.toLp_add _ _)
        filter_upwards [h.ae_comp (Lp.coeFn_add f g)] with x hx
        by_cases hxj : x ∈ j.source
        · rw [Pi.add_apply, indicator_of_mem hxj, indicator_of_mem hxj, indicator_of_mem hxj]
          exact hx hxj
        · simp [hxj]
      map_smul' c f := by
        refine (MemLp.toLp_congr _ ((h.memLp_indicator_comp (Lp.memLp f)).const_smul c) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [h.ae_comp (Lp.coeFn_smul c f)] with x hx
        by_cases hxj : x ∈ j.source
        · rw [Pi.smul_apply, indicator_of_mem hxj, indicator_of_mem hxj]
          exact hx hxj
        · simp [hxj] }
    1 h.norm_toLp_indicator_comp_le

theorem coeFn_carryLp (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    h.carryLp W f =ᵐ[T'.volume] j.source.indicator (f ∘ j) :=
  (h.memLp_indicator_comp (Lp.memLp f)).coeFn_toLp

theorem norm_carryLp_le (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    ‖h.carryLp W f‖ ≤ ‖f‖ :=
  (h.norm_toLp_indicator_comp_le f).trans_eq (one_mul _)

end IsIdentification

end FurtherProofs.Orbifold.MetricFrame
