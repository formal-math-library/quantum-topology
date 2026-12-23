import Canon.Lemmas.Links3.Proofs.HigherCat.GammaSpaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Published3.SegalSpace.GammaObject

/-!
# The value of a map of diagrams over finite pointed sets at an object

A map of diagrams of `n`-uple simplicial spaces on `Γ × (Δ^op)^n` is a map of Γ-objects, and it has
the same values at the objects of the diagram, the vertices of the space at `(⟨1⟩, [0], …, [0])`.
-/

universe u

namespace Published3.Links.GammaObjects

/-- **The value of a map at an object** is that of the map of functors from `Γ` to `n`-uple
simplicial spaces which corresponds to the map of diagrams. -/
theorem mapObject_eq {n : ℕ} {A B : Canon.GammaSpace.{u} n} (F : A ⟶ B) (x : A.Object) :
    Canon.GammaSpace.mapObject F x =
      GammaObject.mapObject ((GammaSpaces.gammaSpaceEquivalence n).functor.map F) x :=
  rfl

end Published3.Links.GammaObjects
