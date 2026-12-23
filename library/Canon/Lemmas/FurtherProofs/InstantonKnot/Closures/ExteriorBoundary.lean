/-
The boundary of an embedded three-manifold and of the exterior of a tube.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.OpenImageInterior
import Canon.Manifold.Orientation

/-!
# The boundary of the exterior of a tube

The boundary of a three-manifold that is embedded in a three-manifold without boundary is its
frontier. For the exterior of a tube this is the boundary torus.

## Main results

* `InstantonKnot.isBoundaryPoint_iff_mem_frontier`: embedded three-manifolds.
* `InstantonKnot.mem_boundary_iff_exists_tube`: the exterior of a tube.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡 3) N} {j : M → N}

theorem bijective_mfderiv_of_preserves (h : o.Preserves o' j) (x : M) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) j x) := by
  obtain ⟨A, hA, -⟩ := h x
  rw [show ⇑(mfderiv (𝓡∂ 3) (𝓡 3) j x) = A from funext fun v => (hA v).symm]
  exact A.bijective

/-- The boundary of an embedded domain is its frontier. -/
theorem isBoundaryPoint_iff_mem_frontier (hj : IsEmbedding j) (hs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j)
    (hd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) j x)) (x : M) :
    (𝓡∂ 3).IsBoundaryPoint x ↔ j x ∈ frontier (range j) := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, frontier, Set.mem_sdiff,
    and_iff_right (subset_closure (mem_range_self x)), not_iff_not, mem_interior_iff_mem_nhds]
  constructor
  · intro hx
    exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hx
      (Eventually.of_forall hs) (hd x)).range_mem_nhds
  · intro h
    refine Manifold.isInteriorPoint_of_nhds_le_map ((hs x).of_le (by simp)) (hd x) ?_
    rw [hj.map_nhds_eq, nhdsWithin_eq_nhds.2 h]

/-- **The boundary of the exterior of a tube** is the boundary torus of the tube. -/
theorem mem_boundary_iff_exists_tube [T2Space N] {K : Knot.Link (𝓡 3) N 1} {T : Knot.Tube K}
    (hj : IsEmbedding j) (hs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j)
    (hd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) j x)) (hT : range j = T.exterior) (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ ∃ (t : ℝ) (w : Circle), j x = T 0 (t, w) := by
  refine (isBoundaryPoint_iff_mem_frontier hj hs hd x).trans ?_
  rw [hT, T.frontier_exterior, mem_iUnion]
  constructor
  · rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h⟩
    rw [Subsingleton.elim i 0] at h
    exact ⟨t, ⟨w, hw⟩, h.symm⟩
  · rintro ⟨t, w, h⟩
    exact ⟨0, (t, w), ⟨trivial, mem_sphere_zero_iff_norm.2 w.norm_coe⟩, h.symm⟩

end FurtherProofs.InstantonKnot
