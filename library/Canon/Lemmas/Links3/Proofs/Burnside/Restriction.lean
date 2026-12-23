import Canon.Published3.Burnside.Subfunctor

/-!
# Convex families and restrictions

The convex families of subsets and the restrictions of the lemmas on functors to the Burnside
category are the official ones.

## Main results

* `Published3.Links.BurnsideRestriction.isConvexFamily_iff`
* `Published3.Links.BurnsideRestriction.restrict_eq`
-/

universe v₁ u₁ u

open CategoryTheory Burnside

namespace Published3.Links.BurnsideRestriction

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})
  (P : ∀ c : C, Set (F.obj ⟨c⟩).carrier)

/-- **Convex families of subsets** are the interval closed ones. -/
theorem isConvexFamily_iff : IsConvexFamily F P ↔ BurnsideFunctor.IsIntervalClosed F P :=
  Iff.rfl

/-- **The restrictions of a functor** to a convex family agree. -/
theorem restrict_eq (hP : IsConvexFamily F P) :
    restrict F P hP = BurnsideFunctor.restriction F P hP :=
  rfl

end Published3.Links.BurnsideRestriction
