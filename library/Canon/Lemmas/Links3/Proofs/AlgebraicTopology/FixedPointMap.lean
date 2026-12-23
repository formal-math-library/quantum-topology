import Canon.CobordismLurie.Equivariant
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# Maps of homotopy fixed points

An equivariant map `f : Y ⟶ R` induces a map of homotopy fixed points. As homotopy fixed points
are equivariant maps out of the universal space `EG`, this is composition with `f`, the map
`CobordismLurie.equivariantPostcompose` at the universal space.

## Main results

* `Published3.Links.FixedPointMap.mapFixedPoints_eq`
-/

universe u

namespace Published3.Links.FixedPointMap

open CategoryTheory HigherCat

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

/-- **Maps of homotopy fixed points**: the map induced by an equivariant map is composition with
it on equivariant maps out of the universal space. -/
theorem mapFixedPoints_eq (f : Y ⟶ R) [IsModHom G f] :
    FusionFieldTheory.mapFixedPoints f =
      CobordismLurie.equivariantPostcompose (homotopyFixedPoints.universalSpace G) f :=
  rfl

end Published3.Links.FixedPointMap
