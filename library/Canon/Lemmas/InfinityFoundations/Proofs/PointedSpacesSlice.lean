/-
The universal left fibration as a projection of the slice under the point.
-/
import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# The universal left fibration and the slice under the point

The universal left fibration is defined with the alternative slice of spaces under the point.  The
slice under the point is equivalent to it over spaces, and both projections are left fibrations.

## Main results

* `InfinityFoundations.isEquivalence_comparison_pointedSpaces`.
-/

universe w

open CategoryTheory Simplicial SSet ComparisonTheorems.ColimitSlice

namespace InfinityFoundations

/-- **The universal left fibration is the projection of the slice under the point**: the map from the
slice of spaces under the point to the alternative slice is an equivalence of infinity-categories, it
lies over spaces, and the projections of both slices are left fibrations. -/
theorem isEquivalence_comparison_pointedSpaces :
    InfinityCat.IsEquivalence
        (comparison (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
          kanComplexNerve.{w})) ∧
      comparison _ ≫ pointedSpacesProjection = projection (SSet.const kanComplexNerve.point :
        (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) ∧
      leftFibrations (projection (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
        kanComplexNerve.{w})) ∧
      leftFibrations pointedSpacesProjection.{w} :=
  have : Quasicategory kanComplexNerve.{w} := quasicategory_infinityCategoryOfSpaces
  ⟨isEquivalence_comparison _, comparison_comp_apex _, leftFibrations_apexMap _,
    InfinityCat.altSlice.leftFibrations_forget _⟩

end InfinityFoundations
