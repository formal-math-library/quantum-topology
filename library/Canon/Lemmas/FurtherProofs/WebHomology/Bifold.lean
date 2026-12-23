/-
Three-manifolds with webs as orbifolds.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.EdgeLift
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Canon.Lemmas.FurtherProofs.WebHomology.VertexMap

/-!
# The orbifolds of a web

A 3-manifold with a web becomes an orbifold with the angle `π` along the edges of the web.

## Main definition

* `FurtherProofs.WebHomology.IsBifold K V`: the orbifolds of the web `K`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold.OrbifoldSpace TightWeb

/-- The orbifold is the manifold `N` with the angle `π` along the edges of the web `K`, and its
local groups at the vertices `V` have four elements. -/
structure IsBifold {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [Orbifold.OrbifoldSpace (𝓡 3) N] (K V : Set N) : Prop where
  mem_regular_iff (y : Cover (𝓡 3) N) : y ∈ (regular : Set (Cover (𝓡 3) N)) ↔ proj y ∉ K
  isLocalDiffeomorphAt {y : Cover (𝓡 3) N} : proj y ∉ K → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ proj y
  exists_edge {y : Cover (𝓡 3) N} : proj y ∈ K \ V → ∃ (f : Space → Cover (𝓡 3) N) (b : Space → N),
    f 0 = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0 ∧
      ∀ᶠ v in 𝓝 0, proj (f v) = b (GaugeAnalysis.WebAtlas.sq v)
  exists_vertex {y : Cover (𝓡 3) N} : proj y ∈ V → ∃ (f : Space → Cover (𝓡 3) N) (b : Space → N),
    f 0 = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧ IsConeChart K V b ∧
      ∀ᶠ v in 𝓝 0, proj (f v) = b (vertexMap v)

end FurtherProofs.WebHomology
