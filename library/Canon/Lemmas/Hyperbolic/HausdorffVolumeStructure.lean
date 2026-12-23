/-
A hyperbolic manifold has finite volume exactly when its Hausdorff measure is finite.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.HalfSpaceModelHausdorff
import Canon.Lemmas.Hyperbolic.QuotientLoops

/-!
# The volume of a hyperbolic manifold as a Hausdorff measure

A chart of a hyperbolic manifold of dimension `n + 1` carries the Hausdorff measure of the distance
of the manifold to the volume `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`. So the manifold has finite volume exactly when
its `(n + 1)`-dimensional Hausdorff measure is finite: the volume depends on the distance alone.

## Main results

* `Hyperbolic.ManifoldStructure.euclideanHausdorffMeasure_eq_density`: the measure in a chart.
* `Hyperbolic.ManifoldStructure.hasFiniteVolume_iff_hausdorffVolume_lt_top`: finite volume.
-/

open MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

noncomputable section

/-- A map that near each point of a set does not increase the distances between points of the set
does not increase the Hausdorff measure of the set. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_image_le_of_locally {Y Z : Type*}
    [EMetricSpace Y] [EMetricSpace Z] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Y] (d : ℕ) {f : Y → Z} {A : Set Y}
    (h : ∀ x ∈ A, ∃ W ∈ 𝓝 x, LipschitzOnWith 1 f (A ∩ W)) :
    (μHE[d] : Measure Z) (f '' A) ≤ (μHE[d] : Measure Y) A := by
  choose! W hW hf using h
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A)
    (f := fun x => interior (W x)) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hW x hx))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have hA : A = ∅ := by simpa using ht
    simp [hA]
  obtain ⟨x, rfl⟩ := htc.exists_eq_range hne
  rw [biUnion_range] at ht
  set D := disjointed fun k => interior (W (x k)) with hD
  have hDm : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k => isOpen_interior.measurableSet
  have hA : A ⊆ ⋃ k, A ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointed]
    exact subset_inter subset_rfl ht
  calc (μHE[d] : Measure Z) (f '' A) ≤ ∑' k, (μHE[d] : Measure Z) (f '' (A ∩ D k)) :=
        (measure_mono ((image_mono hA).trans (image_iUnion.subset))).trans (measure_iUnion_le _)
    _ ≤ ∑' k, (μHE[d] : Measure Y) (A ∩ D k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hDk : D k ⊆ W (x k) :=
          (disjointed_subset (fun k => interior (W (x k))) k).trans interior_subset
        simpa using Hyperbolic.HalfSpaceModel.euclideanHausdorffMeasure_image_le d
          ((hf (x k) (htA (mem_range_self k))).mono (inter_subset_inter_right A hDk))
    _ = ∑' k, (μHE[d] : Measure Y).restrict A (D k) := by
        refine tsum_congr fun k => ?_
        rw [Measure.restrict_apply (hDm k), inter_comm]
    _ = (μHE[d] : Measure Y).restrict A (⋃ k, D k) :=
        (measure_iUnion (disjoint_disjointed _) hDm).symm
    _ ≤ (μHE[d] : Measure Y) A :=
        (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)

namespace Hyperbolic.ManifoldStructure

open HalfSpaceModel (density euclidPoint density_image_eq)

variable {n : ℕ} {M : Type*} [EMetricSpace M]

/-- A chart carries the Hausdorff measure of a hyperbolic manifold to the volume. -/
theorem euclideanHausdorffMeasure_eq_density [MeasurableSpace M] [BorelSpace M]
    (S : ManifoldStructure (n + 1) M) (hed : ∀ x y : M, edist x y = S.pathEDist x y)
    {φ : OpenPartialHomeomorph M (Space (n + 1))} (hφ : φ ∈ S.atlas) {A : Set M}
    (hA : A ⊆ φ.source) :
    (μHE[n + 1] : Measure M) A = density n (Space.coord '' (φ '' A)) := by
  have := S.secondCountableTopology
  borelize (HalfSpaceModel n)
  have h0 : density n (Space.coord '' (φ '' A)) =
      (μHE[n + 1] : Measure (HalfSpaceModel n)) ((φ : M → HalfSpaceModel n) '' A) :=
    density_image_eq (n := n) (φ '' A)
  rw [h0]
  refine le_antisymm ?_ ?_
  · have himg : (φ.symm : HalfSpaceModel n → M) '' ((φ : M → HalfSpaceModel n) '' A) = A := by
      rw [image_image]
      exact (image_congr fun x hx => φ.left_inv (hA hx)).trans (image_id _)
    refine (congrArg _ himg).symm.trans_le
      (euclideanHausdorffMeasure_image_le_of_locally (Y := HalfSpaceModel n) (n + 1) ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨W, hW, hWs, hWd⟩ := S.exists_mem_nhds_pathEDist_eq hφ (hA hx)
    have hxt := φ.map_source (hA hx)
    refine ⟨φ.target ∩ φ.symm ⁻¹' W, Filter.inter_mem (φ.open_target.mem_nhds hxt)
      ((φ.continuousAt_symm hxt).preimage_mem_nhds (by rwa [φ.left_inv (hA hx)])), ?_⟩
    rintro y ⟨-, hyt, hyW⟩ z ⟨-, hzt, hzW⟩
    rw [hed, hWd _ hyW _ hzW, φ.right_inv hyt, φ.right_inv hzt, ENNReal.coe_one, one_mul]
    exact le_rfl
  · refine euclideanHausdorffMeasure_image_le_of_locally (n + 1) fun x hx => ?_
    obtain ⟨W, hW, hWs, hWd⟩ := S.exists_mem_nhds_pathEDist_eq hφ (hA hx)
    refine ⟨W, hW, fun y hy z hz => ?_⟩
    rw [hed, hWd _ hy.2 _ hz.2, ENNReal.coe_one, one_mul]
    exact le_rfl

/-- A hyperbolic manifold has finite volume exactly when the Hausdorff measure of its distance is
finite. -/
theorem hasFiniteVolume_iff_hausdorffVolume_lt_top (S : ManifoldStructure (n + 1) M)
    (hed : ∀ x y : M, edist x y = S.pathEDist x y) :
    S.HasFiniteVolume ↔ hausdorffVolume (n + 1) M < ⊤ := by
  have := S.secondCountableTopology
  borelize M
  rw [hausdorffVolume_eq]
  constructor
  · rintro ⟨c, hc, hmem, hcov, hsum⟩
    have := hc.to_subtype
    refine lt_of_le_of_lt ?_ hsum
    rw [← hcov, biUnion_eq_iUnion]
    refine (measure_iUnion_le _).trans_eq (tsum_congr fun p => ?_)
    exact S.euclideanHausdorffMeasure_eq_density hed (hmem p.1 p.2).1 (hmem p.1 p.2).2
  · intro hfin
    choose φ hφ hx using S.exists_mem_atlas
    obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => (φ x).source)
      fun x => (φ x).open_source.mem_nhds (hx x)
    rcases t.eq_empty_or_nonempty with rfl | hne
    · rw [biUnion_empty] at ht
      exact ⟨∅, countable_empty, by simp, by simpa using ht, by simp⟩
    obtain ⟨x, rfl⟩ := htc.exists_eq_range hne
    rw [biUnion_range] at ht
    set D := disjointed fun k => (φ (x k)).source
    have hDs : ∀ k, D k ⊆ (φ (x k)).source := disjointed_subset fun k => (φ (x k)).source
    have hDm : ∀ k, MeasurableSet (D k) :=
      MeasurableSet.disjointed fun k => (φ (x k)).open_source.measurableSet
    let F : ℕ → OpenPartialHomeomorph M (Space (n + 1)) × Set M := fun k => (φ (x k), D k)
    refine ⟨range F, countable_range F, ?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨hφ _, hDs k⟩
    · rw [biUnion_range, iUnion_disjointed, ht]
    · let g : OpenPartialHomeomorph M (Space (n + 1)) × Set M → ℝ≥0∞ := fun p =>
        density n (Space.coord '' (p.1 '' p.2))
      refine lt_of_le_of_lt ?_ hfin
      calc ∑' p : range F, g p = ∑' p : range F, g (F (rangeSplitting F p)) :=
            tsum_congr fun p => by rw [apply_rangeSplitting F p]
        _ ≤ ∑' k, g (F k) :=
            ENNReal.tsum_comp_le_tsum_of_injective (rangeSplitting_injective F) _
        _ = ∑' k, (μHE[n + 1] : Measure M) (D k) := tsum_congr fun k =>
            (S.euclideanHausdorffMeasure_eq_density hed (hφ _) (hDs k)).symm
        _ = (μHE[n + 1] : Measure M) (⋃ k, D k) := (measure_iUnion (disjoint_disjointed _) hDm).symm
        _ ≤ (μHE[n + 1] : Measure M) univ := measure_mono (subset_univ _)

end Hyperbolic.ManifoldStructure

end
