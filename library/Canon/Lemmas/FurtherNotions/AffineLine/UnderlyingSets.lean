import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The underlying simplicial sets of simplicial modules

## Main definitions

* `FurtherNotions.underlyingSets K`: the functor to simplicial sets of the next universe.
-/

universe u

open CategoryTheory

namespace FurtherNotions

variable (K : Type u) [CommRing K]

/-- The underlying simplicial sets of simplicial modules. -/
def underlyingSets : SimplicialObject (ModuleCat.{u} K) ⥤ SSet.{u + 1} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget _ ⋙ uliftFunctor.{u + 1, u})

end FurtherNotions
