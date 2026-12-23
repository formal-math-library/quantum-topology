/-
The matching objects of multi-simplicial spaces.
-/
import Canon.Lemmas.Links2.Reedy.BoundaryMaps
import Canon.Published2.Reedy.Matching

/-!
# The matching objects of multi-simplicial spaces

The matching object of an `N`-uple simplicial space at a multi-index is the space of the maps from
the boundary of the representable, and the matching map is the restriction to the boundary.

## Main definition

* `Published2.Reedy.matchingIso X a`: the isomorphism of the two spaces.

## Main result

* `Published2.Reedy.matchingMap_matchingIso`: the matching map is the restriction to the boundary.
-/

universe u

open CategoryTheory Limits Opposite HigherCat

noncomputable section

namespace Published2.Reedy

variable {N : ℕ} (X : NUpleSimplicialSpace.{u} N) (a : Fin N → SimplexCategory)

/-- The matching object of an `N`-uple simplicial space is the space of the maps from the boundary
of the representable. -/
def matchingIso : matchingObject (multiSimplices N).op X (op a) ≅ boundaryMaps X a :=
  (limit.isLimit _).conePointUniqueUpToIso (isLimitBoundaryCone X a)

/-- The value of the map from the boundary at a face is the component at this face. -/
theorem matchingIso_hom_value (f : (multiSimplices N).op.MatchingCategory (op a)) :
    (matchingIso X a).hom ≫ boundaryValue X a (faceOfMatching f) =
      limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) f :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp (isLimitBoundaryCone X a) f

/-- The value of the map from the boundary at a restriction of a face. -/
theorem matchingIso_hom_map (f : (multiSimplices N).op.MatchingCategory (op a))
    {m : (Fin N → SimplexCategory)ᵒᵖ} (w : f.obj.right.obj ⟶ m) :
    (matchingIso X a).hom ≫ boundaryValue X a
        ((representableBoundaryPresheaf.{u} a).toFunctor.map w (faceOfMatching f)) =
      limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) f ≫ X.map w := by
  rw [← matchingIso_hom_value, boundaryValue_map]
  exact (Category.assoc _ _ _).symm

/-- The matching map is the restriction to the boundary. -/
theorem matchingMap_matchingIso :
    matchingMap (multiSimplices N).op X (op a) ≫ (matchingIso X a).hom =
      restrictToBoundary X a := by
  refine (isLimitBoundaryCone X a).hom_ext fun f => ?_
  refine (Category.assoc _ _ _).trans ((congrArg _ (matchingIso_hom_value X a f)).trans ?_)
  exact limit.lift_π _ f

end Published2.Reedy
