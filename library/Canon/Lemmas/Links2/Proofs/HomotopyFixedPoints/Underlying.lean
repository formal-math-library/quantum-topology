import Canon.Lemmas.FusionFieldTheory.FixedPoints.DiscreteFibres
import Canon.Published2.HomotopyFixedPoints.Comparison

/-!
# The map underlying a homotopy fixed point

A homotopy fixed point of a simplicial set with an action of a simplicial group is an equivariant
map from the universal space. The proofs on fusion categories forget the equivariance in the same
way as the official notion.
-/

open CategoryTheory HigherCat Simplicial

universe u

namespace Published2.Links.HomotopyFixedPoints

/-- **Underlying maps agree**, for all homotopy fixed points of simplicial sets with an action of
a simplicial group. -/
theorem fixedPointMap_eq_toMap {G R : SSet.{u}} [GrpObj G] [ModObj G R]
    (r : (homotopyFixedPoints G R) _⦋0⦌) :
    FusionFieldTheory.fixedPointMap r = Published2.HomotopyFixedPoints.toMap r :=
  rfl

end Published2.Links.HomotopyFixedPoints
