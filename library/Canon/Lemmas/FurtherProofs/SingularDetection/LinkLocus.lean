/-
Links as curves without ends.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Straight

/-!
# Links as curves without ends

A smooth link in an oriented 3-manifold is a closed one-manifold without ends.

## Main result

* `FarTopology.Excision.isLinkLocus_of_isSmoothLink`
-/

open scoped Manifold ContDiff
open Set

namespace FarTopology.Excision

open GaugeAnalysis.TwistedLinkAtlas

/-- A link in an oriented 3-manifold is a closed curve without ends. -/
theorem isLinkLocus_of_isSmoothLink {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {K : Set Y} (hK : InstantonFloer.IsSmoothLink K) :
    InstantonFloer.IsLinkLocus ∅ K := by
  refine ⟨?_, fun x hx => ?_, fun k hk => hk.2.elim⟩
  · obtain ⟨n, e, he, -, rfl⟩ := hK
    exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  · obtain ⟨n, γ, -, h⟩ := exists_straightCharts (o := o) hK
    obtain ⟨φ, hφ, hx⟩ := h x hx.1
    exact ⟨φ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hφ.smooth hφ.smooth_symm, hx,
      hφ.mem_iff⟩

end FarTopology.Excision
