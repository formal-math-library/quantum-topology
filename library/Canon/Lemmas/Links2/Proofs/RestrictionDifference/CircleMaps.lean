import Canon.Other.Proofs.Lemmas.Topology.CircleEuler
import Canon.Published2.RestrictionDifference

/-!
# The difference of integer functions on two pieces

The proofs use the map that takes two continuous integer functions, on the subsets `A` and `B` of a
space, to the difference of their restrictions to `A ∩ B`, `Canon.CircleMaps.intDiff`.  It is the
official difference of restrictions for the group of integers, for any two subsets.

## Main results

* `Published2.Links.RestrictionDifference.intDiff_eq`
-/

namespace Published2.Links.RestrictionDifference

/-- **The difference on the overlap** of integer functions is the official difference of
restrictions with values in `ℤ`. -/
theorem intDiff_eq {X : Type} [TopologicalSpace X] (A B : Set X) :
    Canon.CircleMaps.intDiff A B =
      Published2.RestrictionDifference.restrictionDifference A B ℤ := by
  ext p x
  rfl

end Published2.Links.RestrictionDifference
