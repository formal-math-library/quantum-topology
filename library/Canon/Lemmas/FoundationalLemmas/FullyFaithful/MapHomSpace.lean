import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality

/-!
# The two maps of mapping spaces induced by a map of simplicial sets

`SSet.Quasicategory.mapHomSpace`, on which full faithfulness rests, is the map that the file on
cones and opposites calls `SSet.homSpaceMapAlong`.
-/

universe u

namespace FoundationalLemmas.FullyFaithful

open CategoryTheory

/-- The map on mapping spaces in the definition of full faithfulness is `homSpaceMapAlong`. -/
theorem mapHomSpace_eq_homSpaceMapAlong {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    SSet.Quasicategory.mapHomSpace f x y = SSet.homSpaceMapAlong f x y :=
  rfl

end FoundationalLemmas.FullyFaithful
