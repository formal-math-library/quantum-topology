/-
The exterior of a link in a 3-manifold is a topological 3-manifold with boundary.
-/
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.TopManifold.Basic

/-!
# The exterior of a link is a 3-manifold

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a second countable Hausdorff
3-manifold `M` without boundary.  The exterior `T.exterior`, with the subspace topology, is a
topological 3-manifold with boundary: around a point off the closed tubular neighbourhood it is
an open subset of `M`, and the points of the boundary tori are boundary points.

* `Knot.Tube.isTopologicalManifold_exterior`: the exterior of a link is a 3-manifold.
-/

open scoped Manifold
open Set Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The exterior of a link in a second countable Hausdorff 3-manifold without boundary is a
topological 3-manifold, possibly with boundary. -/
theorem isTopologicalManifold_exterior [T2Space M] [SecondCountableTopology M] (T : Tube L) :
    TopManifold.IsTopologicalManifold 3 ↥T.exterior := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun y => ?_
  by_cases hy : (y : M) ∈ T.closedTube
  · -- a point of a boundary torus is a boundary point
    have hb : y ∈ TopManifold.boundary 3 ↥T.exterior := by
      rw [T.boundary_exterior]
      rw [T.closedTube_eq] at hy
      exact hy.resolve_left y.2
    obtain ⟨Φ, hΦ, -⟩ := hb
    exact ⟨Φ, hΦ⟩
  · -- off the closed tube the exterior is an open subset of `M`
    have hU : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
    have hsub : T.closedTubeᶜ ⊆ T.exterior := by
      intro x hx hx'
      apply hx
      rw [T.closedTube_eq]
      exact Or.inl hx'
    have hf : IsOpenEmbedding (inclusion hsub) :=
      IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)
    have hW : TopManifold.IsTopologicalManifold 3 ↥T.closedTubeᶜ :=
      (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := M)).of_isOpen hU
    obtain ⟨Φ, hΦ⟩ := hW.exists_halfSpace_chart ⟨(y : M), hy⟩
    have : Nonempty ↥T.closedTubeᶜ := ⟨⟨(y : M), hy⟩⟩
    have hy' : inclusion hsub ⟨(y : M), hy⟩ = y := Subtype.ext rfl
    refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨⟨_, hy'⟩, ?_⟩
    rw [mem_preimage, ← hy']
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ

end Knot.Tube
