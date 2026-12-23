/-
The restriction of a spatial refinement and the official one.
-/
import Canon.Published3.Burnside.RefinementRestriction

/-!
# Restrictions of spatial refinements

The restriction of a spatial refinement to a convex family of subsets keeps the little boxes with
labels between these subsets.  The official restriction has the same boxes.

## Main results

* `Published3.Links.RefinementRestrictions.refinementRestriction_eq`
-/

open CategoryTheory Burnside

universe v₁ u₁ u

namespace Published3.Links.RefinementRestrictions

/-- The official restriction of a spatial refinement is the one of the proofs. -/
theorem refinementRestriction_eq {C : Type u₁} [Category.{v₁} C]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
    {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (R : SpatialRefinement F k) (hP : IsConvexFamily F P) :
    BurnsideFunctor.refinementRestriction R hP = R.restrict hP := rfl

end Published3.Links.RefinementRestrictions
