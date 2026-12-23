import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold

/-!
# The boundary of the half of a submanifold

## Main result

* `FurtherNotions.isBoundaryPoint_iff_of_range_eq`: an embedding of a compact manifold onto the half of
  a submanifold on one side of a hyperplane carries the boundary to the hyperplane.
-/

open Set Function HigherBord Manifold
open scoped ContDiff

namespace FurtherNotions

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {N : Set V} {L : V →L[ℝ] ℝ} {W : Type} [TopologicalSpace W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] {j : W → V}

/-- An embedding of a compact manifold onto the half of a submanifold on one side of a hyperplane,
which the submanifold crosses transversally, carries the boundary to the hyperplane. -/
theorem isBoundaryPoint_iff_of_range_eq (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → IsSubmersiveOnAt (m + 1) N (L : V →ₗ[ℝ] ℝ) ⊤ y) (hj : Continuous j)
    (hinj : Injective j) (hr : range j = {y | y ∈ N ∧ 0 ≤ L y}) (w : W) :
    (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ L (j w) = 0 := by
  have hK := exists_domainChart_half hN hL
  let _ := DomainChart.chartedSpace hK
  have hmem w : j w ∈ {y | y ∈ N ∧ 0 ≤ L y} := hr.subset ⟨w, rfl⟩
  let e : W ≃ₜ {y | y ∈ N ∧ 0 ≤ L y} := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun w => (⟨j w, hmem w⟩ : {y | y ∈ N ∧ 0 ≤ L y}))
      ⟨fun w w' h => hinj (congrArg Subtype.val h), fun y => by
        obtain ⟨w, hw⟩ := hr.ge y.2
        exact ⟨w, Subtype.ext hw⟩⟩) (hj.subtype_mk _)
  obtain ⟨C, hC, hCx⟩ := exists_domainChart_half_coord hN hL (e w)
  rw [← Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding _ (𝓡∂ (m + 1)) e.isOpenEmbedding,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    DomainChart.isInteriorPoint_iff hK C _ hC, interior_range_modelWithCornersEuclideanHalfSpace]
  exact (not_congr hCx).trans (not_lt.trans ⟨fun h => h.antisymm (hmem w).2, fun h => h.le⟩)

end FurtherNotions
