import Canon.Published2.SegalSpace.InvertibleArrows
import Canon.TangleGeneral.Free.Proofs.Freeness.Arrows

/-!
# Invertible arrows of constructions on n-uple simplicial spaces

The proofs about free n-categories attach to a construction `L` of simplicial spaces from n-uple
simplicial spaces the construction of the spaces of invertible arrows. It is `L` followed by the
official functor that takes a simplicial space to its space of invertible arrows.

## Main statements

* `Published2.Links.TangleGeneral.invArrows_eq`: the spaces of invertible arrows.
* `Published2.Links.TangleGeneral.toInvArrows_eq`: the maps that take an object to its identity
  arrow.
-/

universe u

open CategoryTheory HigherCat TangleGeneral.Freeness

namespace Published2.Links.TangleGeneral

variable {N : ℕ} (L : NUpleSimplicialSpace.{u} N ⥤ SimplicialObject SSet.{u})

/-- The spaces of invertible arrows agree. -/
theorem invArrows_eq : invArrows L = L ⋙ invSpaceFunctor :=
  rfl

/-- The maps that take an object to its identity arrow agree. -/
theorem toInvArrows_eq : toInvArrows L = Functor.whiskerLeft L identityArrows :=
  rfl

end Published2.Links.TangleGeneral
