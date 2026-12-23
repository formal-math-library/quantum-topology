/-
The norms of the sums of sections over the fibres of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local

/-!
# Norms of sums over the fibres

The sum over the fibres of a section with support in a uniformised set of the manifold over an
orbifold is bounded by the section in every Lebesgue space.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.eLpNorm_le_of_sum`: the bound.
* `FurtherProofs.Orbifold.MetricFrame.integral_eq_of_sum`: the integrals agree.
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  (T : MetricFrame I X n) {W : Set (Cover I X)} {a : Finset (Move I X)} {m : Move I X}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] in
/-- Moves permute the points of a uniformised set. -/
theorem _root_.FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.surjOn_move
    (hW : IsUniformized W a) (hm : m ∈ a) : SurjOn (move m) W W := fun v hv => by
  have h1 : (W ∩ proj ⁻¹' {proj v}).Finite := (a.finite_toSet.image _).subset (hW.surjOn hv)
  have h2 : MapsTo (move m) (W ∩ proj ⁻¹' {proj v}) (W ∩ proj ⁻¹' {proj v}) := fun u hu =>
    ⟨hW.mapsTo hm hu.1, (proj_move m (hW.subset_source hm hu.1)).trans hu.2⟩
  obtain ⟨u, hu, huv⟩ := ((h1.injOn_iff_bijOn_of_mapsTo h2).1 ((move m).injOn.mono
    (inter_subset_left.trans (hW.subset_source hm)))).surjOn ⟨hv, rfl⟩
  exact ⟨u, hu.1, huv⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Moves of a uniformised set keep the volume. -/
theorem map_move_restrict (hW : IsUniformized W a) (hm : m ∈ a) :
    (T.cover.volume.restrict W).map (move m) = T.cover.volume.restrict W := by
  have h1 : AEMeasurable (move m) (T.cover.volume.restrict W) :=
    ((move m).continuousOn.mono (hW.subset_source hm)).aemeasurable hW.isOpen.measurableSet
  set c := (move m).restrOpen regular isOpen_regular with hc
  have h2 : AEMeasurable c (T.cover.volume.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have h0 := measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular
  refine Measure.ext fun B hB => ?_
  have h3 : T.cover.volume.restrict c.source (c ⁻¹' (B ∩ W)) =
      T.cover.volume.restrict c.target (B ∩ W) := by
    rw [← Measure.map_apply_of_aemeasurable h2 (hB.inter hW.isOpen.measurableSet),
      (T.isIdentification_move m).map_restrict]
  rw [Measure.restrict_apply' c.open_source.measurableSet,
    Measure.restrict_apply' c.open_target.measurableSet] at h3
  rw [Measure.map_apply_of_aemeasurable h1 hB, Measure.restrict_apply hB,
    Measure.restrict_apply' hW.isOpen.measurableSet]
  refine (measure_congr ?_).trans (h3.trans (measure_congr ?_))
  · filter_upwards [h0] with u hu
    refine propext ⟨fun hu' => ⟨⟨hu'.1, hW.mapsTo hm hu'.2⟩, hW.subset_source hm hu'.2,
      not_not.1 hu⟩, fun hu' => ⟨hu'.1.1, ?_⟩⟩
    obtain ⟨v, hv, hvu⟩ := hW.surjOn_move hm hu'.1.2
    rwa [← (move m).injOn (hW.subset_source hm hv) hu'.2.1 hvu]
  · filter_upwards [h0] with u hu
    refine propext ⟨fun hu' => hu'.1, fun hu' => ⟨hu', ?_⟩⟩
    obtain ⟨v, hv, rfl⟩ := hW.surjOn_move hm hu'.2
    exact c.map_source ⟨hW.subset_source hm hv,
      (move_mem_regular_iff _ (hW.subset_source hm hv)).1 (not_not.1 hu)⟩

variable {T} {V : Type*} [NormedAddCommGroup V] {f : X → V} {s : Cover I X → V} {p : ℝ≥0∞}

/-- Sections in a Lebesgue space on compact sets are so on the manifold. -/
theorem memLp_comp_proj_of_isCompact (hp : 1 ≤ p)
    (hf : ∀ K : Set X, IsCompact K → MemLp f p (T.volume.restrict K)) (L : Set (Cover I X))
    (hL : IsCompact L) : MemLp (f ∘ proj) p (T.cover.volume.restrict L) := by
  obtain ⟨C, hC1, hC⟩ := T.exists_map_restrict_le hL
  exact memLp_comp_proj hC1 hC hp (hf _ (hL.image continuous_proj))

/-- **Sums over the fibres** are bounded by the section. -/
theorem eLpNorm_le_of_sum (hW : IsUniformized W a) (hf : AEStronglyMeasurable f T.volume)
    (hs : AEStronglyMeasurable s (T.cover.volume.restrict W)) (hp : 1 ≤ p)
    (h : ∀ᵐ u ∂T.cover.volume.restrict W, f (proj u) = ∑ m ∈ a, s (move m u))
    (h0 : ∀ x ∉ proj '' W, f x = 0) :
    eLpNorm f p T.volume ≤ a.card * eLpNorm s p (T.cover.volume.restrict W) := by
  have h1 : Measurable (proj : Cover I X → X) := continuous_proj.measurable
  have h2 (m : Move I X) (hm : m ∈ a) : AEMeasurable (move m) (T.cover.volume.restrict W) :=
    ((move m).continuousOn.mono (hW.subset_source hm)).aemeasurable hW.isOpen.measurableSet
  have h3 (m : Move I X) (hm : m ∈ a) :
      AEStronglyMeasurable s ((T.cover.volume.restrict W).map (move m)) :=
    hs.mono_measure (T.map_move_restrict hW hm).le
  have h4 : f ∘ proj =ᵐ[T.cover.volume.restrict W] ∑ m ∈ a, s ∘ move m := by
    filter_upwards [h] with u hu
    rw [Function.comp_apply, hu, Finset.sum_apply]
    rfl
  have h5 : AEStronglyMeasurable f ((T.cover.volume.restrict W).map proj) := by
    refine hf.mono_ac (Measure.AbsolutelyContinuous.trans ?_ T.quasiMeasurePreserving_proj.2)
    exact Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self h1)
  calc eLpNorm f p T.volume = eLpNorm f p (T.volume.restrict (proj '' W)) :=
        (eLpNorm_restrict_eq_of_support_subset fun x hx => by_contra fun h => hx (h0 x h)).symm
    _ ≤ eLpNorm f p ((T.cover.volume.restrict W).map proj) :=
        eLpNorm_mono_measure _ (T.restrict_image_le hW.isOpen)
    _ = eLpNorm (∑ m ∈ a, s ∘ move m) p (T.cover.volume.restrict W) := by
        rw [eLpNorm_map_measure h5 h1.aemeasurable, eLpNorm_congr_ae h4]
    _ ≤ ∑ m ∈ a, eLpNorm (s ∘ move m) p (T.cover.volume.restrict W) :=
        eLpNorm_sum_le (fun m hm => (h3 m hm).comp_aemeasurable (h2 m hm)) hp
    _ ≤ a.card • eLpNorm s p (T.cover.volume.restrict W) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
        rw [← eLpNorm_map_measure (h3 m hm) (h2 m hm)]
        rw [T.map_move_restrict hW hm]
    _ = a.card * eLpNorm s p (T.cover.volume.restrict W) := nsmul_eq_mul _ _

/-- **Integrals of sums over the fibres** are those of the section. -/
theorem integral_eq_of_sum [NormedSpace ℝ V] (hW : IsUniformized W a)
    (hf : AEStronglyMeasurable f T.volume) (hs : Integrable s T.cover.volume)
    (h : ∀ᵐ u ∂T.cover.volume.restrict W, f (proj u) = ∑ m ∈ a, s (move m u))
    (h0 : ∀ x ∉ proj '' W, f x = 0) (hs0 : ∀ u ∉ W, s u = 0) :
    ∫ x, f x ∂T.volume = ∫ u, s u ∂T.cover.volume := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs0]
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
  have h1 (m : Move I X) (hm : m ∈ a) : AEMeasurable (move m) (T.cover.volume.restrict W) :=
    ((move m).continuousOn.mono (hW.subset_source hm)).aemeasurable hW.isOpen.measurableSet
  have h2 (m : Move I X) (hm : m ∈ a) :
      Integrable s ((T.cover.volume.restrict W).map (move m)) := by
    rw [T.map_move_restrict hW hm]
    exact hs.integrableOn
  refine smul_right_injective V (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm) :
    (a.card : ℝ) ≠ 0) ?_
  simp only
  rw [← T.setIntegral_comp_proj hW hf, integral_congr_ae h, integral_finsetSum a fun m hm =>
    show Integrable (fun u => s (move m u)) _ from (h2 m hm).comp_aemeasurable (h1 m hm),
    Nat.cast_smul_eq_nsmul]
  refine Finset.sum_eq_card_nsmul fun m hm => ?_
  rw [← integral_map (h1 m hm) (h2 m hm).1, T.map_move_restrict hW hm]

end FurtherProofs.Orbifold.MetricFrame
