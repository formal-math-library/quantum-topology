/-
The cones under a vertex of a simplicial set.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Cones
import Canon.Published2.Decalage.Projection

/-!
# The cones under a vertex of a simplicial set

The proofs take the simplices with a given first vertex `z` as the cones under `z`, and forget this
vertex. The cones are the fibre over `z` of the official map from the décalage that keeps the new
vertex alone, and forgetting the vertex is the official projection of the décalage.

## Main results

* `Published2.Links.Decalage.mem_conesFrom_iff`
* `Published2.Links.Decalage.conesTail_eq_proj`
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace Published2.Links.Decalage

variable {X : SSet.{u}} (z : X _⦋0⦌)

/-- The décalage of a simplicial set in the proofs is the official one. -/
theorem decalage_eq_dec (X : SSet.{u}) : decalage X = (Published2.Decalage.dec _).obj X :=
  rfl

/-- The cones under `z` are the simplices of the décalage whose new vertex is `z`. -/
theorem mem_conesFrom_iff {n : SimplexCategoryᵒᵖ} (x : (decalage X).obj n) :
    x ∈ (conesFrom z).obj n ↔ ((Published2.Decalage.vertex _).app X).app n x = z :=
  Iff.rfl

/-- **The projection of the cones.** For every vertex of every simplicial set, the projection of the
cones under the vertex is the official projection of the décalage on the simplices whose new vertex
is the given one. -/
theorem conesTail_eq_proj :
    conesTail z = (conesFrom z).ι ≫ (Published2.Decalage.proj _).app X :=
  rfl

end Published2.Links.Decalage
