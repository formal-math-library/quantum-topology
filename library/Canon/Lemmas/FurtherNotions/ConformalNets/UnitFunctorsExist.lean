/-
Functors of identity sectors exist along every collapse of the gap.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs

/-!
# Functors of identity sectors exist

The vacuum sector of a defect, twisted by a collapse of the gap, is its identity sector. These
identifications carry the maps of vacuum sectors to maps of identity sectors, which makes a functor.

## Main results

* `FurtherNotions.ConformalNets.exists_leftUnitFunctor`,
  `FurtherNotions.ConformalNets.exists_rightUnitFunctor`: every collapse has such a functor.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

variable (O : FieldTheoryResults.ConformalNets.Operations) {Φ : ℝ → ℝ}

/-- **Every left collapse of the gap has a functor of left identity sectors.** -/
theorem exists_leftUnitFunctor (hΦ : Sector.IsLeftCollapse Φ) :
    ∃ u F, IsLeftUnitFunctor O Φ u F := by
  obtain ⟨u, hu⟩ := O.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΦ)
  exact ⟨_, _, O.isLeftUnitFunctor hΦ hu⟩

/-- **Every right collapse of the gap has a functor of right identity sectors.** -/
theorem exists_rightUnitFunctor (hΦ : Sector.IsRightCollapse Φ) :
    ∃ v F, IsRightUnitFunctor O Φ v F := by
  obtain ⟨v, hv⟩ := O.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ)
  exact ⟨_, _, O.isRightUnitFunctor hΦ hv⟩

end FurtherNotions.ConformalNets

end
