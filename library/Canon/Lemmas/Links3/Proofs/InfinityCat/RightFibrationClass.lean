import Canon.Lemmas.Links3.Proofs.InfinityCat.Cofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right

/-!
# The class of right fibrations

`SSet.rightFibrations_o` is the class of the official right fibrations
`InfinityCat.IsRightFibration`: the one lifts against the horns of positive index through Mathlib's
lifting property, the other fills these horns.
-/

universe u

namespace Published3.Links

/-- **The class of right fibrations.** A map of simplicial sets belongs to it exactly when it is an
official right fibration. -/
theorem rightFibrations_iff {S T : SSet.{u}} (q : S ⟶ T) :
    SSet.rightFibrations_o q ↔ InfinityCat.IsRightFibration q :=
  (isRightFibration_iff q).symm

end Published3.Links
