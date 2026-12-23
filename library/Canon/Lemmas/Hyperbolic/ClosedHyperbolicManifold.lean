/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Lemmas.TopManifold.Closed

/-!
# Compact hyperbolic manifolds are closed manifolds

A chart of a hyperbolic structure of dimension `n + 1` takes its values in the upper half-space
`Uⁿ⁺¹`, an open subset of `ℝⁿ⁺¹`. So a hyperbolic manifold of dimension `n + 1` is a manifold
without boundary, and a compact one is a closed manifold in the sense of
`TopManifold.IsClosedManifold`.

## Main results

* `Hyperbolic.ManifoldStructure.exists_chart_euclideanSpace`: every point of a hyperbolic
  manifold of dimension `n + 1` lies in the domain of an open partial homeomorphism to `ℝⁿ⁺¹`.
* `Hyperbolic.ManifoldStructure.isClosedManifold`: a compact hyperbolic manifold of dimension
  `n + 1` is a closed manifold of dimension `n + 1`.
* `Hyperbolic.ManifoldStructure.pathConnectedSpace`: a connected hyperbolic manifold of positive
  dimension is path connected.
-/

open Topology

namespace Hyperbolic

namespace ManifoldStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- Every point of a hyperbolic manifold of dimension `n + 1` lies in the domain of an open
partial homeomorphism to `ℝⁿ⁺¹`: a chart of the hyperbolic structure followed by the inclusion
of the upper half-space in `ℝⁿ⁺¹`. -/
theorem exists_chart_euclideanSpace (s : ManifoldStructure (n + 1) M) (x : M) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))), x ∈ Φ.source := by
  obtain ⟨φ, -, hx⟩ := s.exists_mem_atlas x
  let φ' : OpenPartialHomeomorph M (HalfSpaceModel n) := φ
  let ι : OpenPartialHomeomorph (HalfSpaceModel n) (EuclideanSpace ℝ (Fin (n + 1))) :=
    IsOpenEmbedding.toOpenPartialHomeomorph (Subtype.val : HalfSpaceModel n → _)
      HalfSpaceModel.isOpenEmbedding_val
  refine ⟨φ'.trans ι, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, Set.mem_univ _⟩

/-- A compact hyperbolic manifold of dimension `n + 1` is a closed manifold of dimension
`n + 1`. -/
theorem isClosedManifold [CompactSpace M] (s : ManifoldStructure (n + 1) M) :
    TopManifold.IsClosedManifold (n + 1) M :=
  have := s.t2Space
  TopManifold.isClosedManifold_of_compactSpace s.exists_chart_euclideanSpace

/-- A connected hyperbolic manifold of positive dimension is path connected. -/
theorem pathConnectedSpace [ConnectedSpace M] (s : ManifoldStructure (n + 1) M) :
    PathConnectedSpace M :=
  have := s.locallyPathConnectedSpace
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

end ManifoldStructure

end Hyperbolic
