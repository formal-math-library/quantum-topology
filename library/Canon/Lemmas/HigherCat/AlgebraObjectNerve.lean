import Canon.HigherCat.MoritaObject
import Canon.Lemmas.HigherCat.AlgChainObject

/-!
# The object given by an algebra with no tensor products

With no tensor products the base `N((Δ⁰)ᵒᵖ)` is a point and a map `A` from the base to a
simplicial set `C` is a vertex of `C`, its value.  The object of the uple space of all maps
given by `A` is then the chain of length zero classified by that vertex.

## Main results

* `HigherCat.objMap_algChainMap`: the chain classified by the value of `A` is the object
  given by `A`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace HigherCat

open NUpleSimplicialSpace

/-- With no tensor products, the map that sends a simplex to the chain that it classifies
sends the value of a map `A` from the base to the object given by `A`. -/
theorem objMap_algChainMap (C : SSet.{u}) (A : NDelta.{u} 0 ⟶ C) :
    objMap (algChainMap C) (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) = algObj A :=
  objMap_algChainMap_eq C A

end HigherCat
