/-
The charts of the theta web.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Gluing
import Canon.Manifold.Orientation.Euclidean

/-!
# The theta web

The theta web in the three-sphere has two vertices and three edges between them.  Both vertices
have charts on all of space, and these together cover the sphere.

## Main definition

* `FurtherProofs.WebHomology.IsTheta o K V A c`: the charts.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.WebHomology

open TightWeb

/-- The manifold `M` is the union of the two cone charts `c`, and off their centres these differ by
`turn A`. -/
structure IsTheta {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (K V : Set M) (A : Space ≃ₗᵢ[ℝ] Space)
    (c : Bool → Space → M) : Prop where
  isConeChart (s : Bool) : IsConeChart K V (c s)
  preservesAt (s : Bool) {x : Space} : x ≠ 0 →
    (Manifold.Orientation.euclidean 3).PreservesAt o (c s) x
  eq_iff (x y : Space) : c false x = c true y ↔ x ≠ 0 ∧ turn A x = y
  exists_eq (z : M) : ∃ s x, c s x = z

end FurtherProofs.WebHomology
