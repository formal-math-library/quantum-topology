/-
The complement of a closed set of a sphere is an open subset of Euclidean space.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The complement of a closed set in a sphere

Let `Z` be a closed set of the unit sphere `Sⁿ` of `ℝⁿ⁺¹` and `v` a point of `Z`.  The
stereographic projection from `v` maps the complement of `Z` homeomorphically onto an open set of
`ℝⁿ`.

* `FoxMilnor.complChart v Z`: the stereographic projection from `v` on the complement of `Z`.
* `FoxMilnor.isOpenEmbedding_complChart`: it is an open embedding.
-/

open Metric Module

namespace FoxMilnor

variable {n : ℕ} {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}

/-- The Euclidean space `ℝⁿ⁺¹` has dimension `n + 1`: the form in which the stereographic
projection of its unit sphere to `ℝⁿ` asks for the dimension. -/
local instance factFinrankEuclideanSpace :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The stereographic projection from the point `v` of the sphere, on the complement of a set
`Z` of the sphere. -/
noncomputable def complChart (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (Z : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ↥Zᶜ → EuclideanSpace ℝ (Fin n) :=
  fun y => stereographic' n v (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The stereographic projection from a point of a closed set `Z` of the sphere is an open
embedding of the complement of `Z` in Euclidean space. -/
theorem isOpenEmbedding_complChart {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hZ : IsClosed Z) (hv : v ∈ Z) : Topology.IsOpenEmbedding (complChart v Z) := by
  have hsub : Zᶜ ⊆ (stereographic' n v).source := fun y hy => by
    rw [stereographic'_source]
    exact fun h => hy (h ▸ hv)
  have h1 : Topology.IsOpenEmbedding
      (Set.inclusion hsub : ↥Zᶜ → ↥(stereographic' n v).source) :=
    Topology.IsOpenEmbedding.inclusion hsub (hZ.isOpen_compl.preimage continuous_subtype_val)
  have h2 : Topology.IsOpenEmbedding
      ((stereographic' n v).source.domRestrict (stereographic' n v)) :=
    (stereographic' n v).isOpenEmbedding_restrict
  have heq : complChart v Z =
      (stereographic' n v).source.domRestrict (stereographic' n v) ∘ Set.inclusion hsub :=
    funext fun y => by
      simp only [complChart, Function.comp_apply, Set.domRestrict_apply]
  rw [heq]
  exact h2.comp h1

end FoxMilnor
