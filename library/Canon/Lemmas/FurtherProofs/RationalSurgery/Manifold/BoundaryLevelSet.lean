/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The image of the boundary under a local diffeomorphism is locally a level set

Let `f : M → N` be a smooth map between manifolds modelled on a Euclidean half-space whose
differential is bijective at a boundary point `x`, and let `f x` be an interior point of `N`, as
happens when two boundary arcs of a surface are glued.  Then near `f x` the image of the boundary
of `M` near `x` is a smooth hypersurface: the zero set of a smooth function with nonzero
differential.

In the chart at `x` the map is defined on a half-space only.  Its restriction to the bounding
hyperplane `ℓ = 0` is extended to the whole space by `u ↦ φ (u - ℓ u • e₀) + ℓ u • A e₀`, with
`A` the differential at the point; the extension is smooth with differential `A` at the point, so
it has a smooth local inverse `Θ⁻¹`, and `ℓ ∘ Θ⁻¹`, read in the chart at `f x`, is the function.

## Main results

* `Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero`: in a chart, the boundary points
  are the points whose first coordinate is `0`.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace FurtherProofs.RationalSurgery.Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- In a chart of a smooth manifold modelled on a half-space, the boundary points are the points
whose first coordinate vanishes. -/
theorem isBoundaryPoint_iff_extChartAt_apply_zero {x w : M}
    (hw : w ∈ (chartAt (EuclideanHalfSpace n) x).source) :
    (𝓡∂ n).IsBoundaryPoint w ↔ extChartAt (𝓡∂ n) x w 0 = 0 := by
  have hnn : 0 ≤ extChartAt (𝓡∂ n) x w 0 := by
    have h : extChartAt (𝓡∂ n) x w ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hint : (𝓡∂ n).IsInteriorPoint w ↔ 0 < extChartAt (𝓡∂ n) x w 0 := by
    rw [(𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) x) hw]
    constructor
    · intro h
      have h' := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
      exact h'
    · intro h
      have hopen : IsOpen ((𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∩
          interior (Set.range (𝓡∂ n))) :=
        ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
          (𝓡∂ n).continuous_symm).inter isOpen_interior
      refine mem_interior.2 ⟨_, ?_, hopen, ?_⟩
      · rw [OpenPartialHomeomorph.extend_target]
        exact Set.inter_subset_inter_right _ interior_subset
      · have ht : extChartAt (𝓡∂ n) x w ∈ (extChartAt (𝓡∂ n) x).target :=
          (extChartAt (𝓡∂ n) x).map_source (by rwa [extChartAt_source])
        rw [extChartAt_target] at ht
        refine ⟨ht.1, ?_⟩
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact h
  rw [(𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint, hint]
  constructor
  · intro h
    exact le_antisymm (not_lt.1 h) hnn
  · intro h
    rw [h]
    exact lt_irrefl 0

end FurtherProofs.RationalSurgery.Manifold.HalfSpace
