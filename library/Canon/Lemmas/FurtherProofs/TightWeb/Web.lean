/-
Webs in a 3-manifold.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Webs in a 3-manifold

A web is a closed set that is a smooth curve off finitely many points, its vertices, and a tripod
at each of these.

## Main definitions

* `FurtherProofs.TightWeb.IsConeChart`: charts at the vertices of a web.
* `FurtherProofs.TightWeb.IsWeb`: webs in a 3-manifold.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- Euclidean 3-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- The standard tripod: three rays from the origin in the plane of the first two coordinates, at
equal angles. -/
def tripod : Set Space :=
  {x | x 2 = 0 ∧ ∃ (k : Fin 3) (t : ℝ), 0 ≤ t ∧ x 0 = t * Real.cos (2 * Real.pi * k / 3) ∧
    x 1 = t * Real.sin (2 * Real.pi * k / 3)}

/-- A chart at a vertex of a web `K` with vertices `V`: an open embedding of space, a local
diffeomorphism off the origin, in which the web is the standard tripod and the origin is the only
vertex. -/
structure IsConeChart (K V : Set N) (b : Space → N) : Prop where
  isOpenEmbedding : IsOpenEmbedding b
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ b {0}ᶜ
  preimage_web : b ⁻¹' K = tripod
  preimage_vertices : b ⁻¹' V = {0}

/-- A web in a 3-manifold with its vertices: a closed set that is a smooth curve off finitely many
points, and a tripod at each of these. -/
structure IsWeb (K V : Set N) : Prop where
  isClosed : IsClosed K
  finite_vertices : V.Finite
  exists_lineChart : ∀ x ∈ K \ V, ∃ φ : OpenPartialHomeomorph N Space, x ∈ φ.source ∧ φ x = 0 ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.source, y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0
  exists_coneChart : ∀ v ∈ V, ∃ b, IsConeChart K V b ∧ b 0 = v

end FurtherProofs.TightWeb
