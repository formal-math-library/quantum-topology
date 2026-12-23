/-
The invertible arrows of a construction of simplicial spaces, in the proofs and in the library.
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Arrows
import Canon.Published2.SegalSpace.InvertibleArrows

/-!
# Invertible arrows of constructions of simplicial spaces

The proofs attach to a construction `L` of simplicial spaces from diagrams of simplicial sets the
construction of the spaces of invertible arrows.  It is `L` followed by the functor that takes a
simplicial space to its space of invertible arrows.

## Main statements

* `Published2.Links.HigherCat.invArrows_eq`: the spaces of invertible arrows.
* `Published2.Links.HigherCat.toInvArrows_eq`: the maps that take an object to its identity arrow.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.HigherCat

variable {D : Type} [SmallCategory D] (L : (D ⥤ SSet.{u}) ⥤ SimplicialObject SSet.{u})

/-- The invertible arrows of a construction of simplicial spaces are this construction followed by
the functor of the invertible arrows of a simplicial space. -/
theorem invArrows_eq : CobordismLurie.AnyUniverse.invArrows L = L ⋙ invSpaceFunctor := rfl

/-- The identity arrows of a construction of simplicial spaces are the natural map of the identity
arrows of a simplicial space, at the values of the construction. -/
theorem toInvArrows_eq :
    CobordismLurie.AnyUniverse.toInvArrows L = Functor.whiskerLeft L identityArrows := rfl

end Published2.Links.HigherCat
