/-
Colimit cocones given by cylinders: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones

/-!
# Colimit cylinders and colimit cocones

A cocone under a diagram `K ⟶ X` with vertex `z` is a map out of the cylinder `K ⊗ Δ[1]` that is
constant at `z` over the vertex `1`.  `SSet.IsColimitCylinder` asks that the vertex which it gives
in the simplicial set of cocones be initial, the official `InfinityCat.IsColimitCocone` that the
vertex which it gives in the alternative slice under the diagram be strongly initial.  The two hold
for the same maps.

## Main results

* `Published2.Links.Quasicategory.isColimitCylinder_iff`: the two notions hold for the same maps out
  of a cylinder and the same vertices, in every simplicial set.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Published2.Links.Quasicategory

/-- A map out of a cylinder is a colimit cylinder with vertex `z` if and only if it is a colimit
cocone with vertex `z` in the official sense, for every map and every vertex of a simplicial set. -/
theorem isColimitCylinder_iff {K X : SSet.{u}} (k : K ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌) :
    SSet.IsColimitCylinder k z ↔ InfinityCat.IsColimitCocone k z :=
  InfinityCat.isColimitCocone_iff_isColimitCylinder.symm

end Published2.Links.Quasicategory
