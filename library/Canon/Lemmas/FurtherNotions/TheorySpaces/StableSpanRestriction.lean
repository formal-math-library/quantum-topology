/-
The comparison of stable and reflection positive theories as a restriction.
-/
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation

/-!
# The comparison of theories is restriction from the stable span

A theory on the stable span has a positive part, a stable theory, and a restriction to dimension
`n`, a reflection positive theory with the homotopy between its two Hermitian theories. The map
(8.18) of Freed and Hopkins is the only class of maps that takes the one to the other.

## Main results

* `FurtherNotions.TheorySpaces.eq_comparison_iff`
-/

open CategoryTheory HigherCat CobordismProgram Supplements

namespace FurtherNotions.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- **The map (8.18) is restriction from the stable span.** A class of maps from the stable theories
to the reflection positive ones is the map (8.18) exactly when it takes the positive part of each
family of theories on the stable span to the restriction of that family to dimension `n`, with its
theory with reflection structure, its positive part and the homotopy between them. -/
theorem eq_comparison_iff
    {c : HomotopyClass (stableTheories T) (reflectionPositiveTheories T)} :
    c = comparison T ↔
      HomotopyClass.precomp (stablePart T.reflectionLift (theoryTarget m andersonDual)) _ c =
        HomotopyClass.mk
          (positivityPullback.restrict (deltaSpan.map T.reflectionLift.stageToStableSpan) _) := by
  refine ⟨fun h => h ▸ Supplements.TheorySpaces.precomp_comparisonInto _ _, fun h => ?_⟩
  exact (isWeakEquivalence_stablePart T.reflectionLift (theoryTarget m andersonDual)
    (theoriesInto T.reflectionLift andersonDual)).1
      (h.trans (Supplements.TheorySpaces.precomp_comparisonInto _ _).symm)

end FurtherNotions.TheorySpaces
