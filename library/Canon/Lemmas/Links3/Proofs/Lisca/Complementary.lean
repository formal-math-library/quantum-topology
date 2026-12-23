import Canon.Lemmas.Greene.Complementary
import Canon.Lemmas.Links3.Proofs.Lisca.GrowPair

/-!
# Complementary strings are dual strings

The proof of the lens space realisation theorem grows the pairs of complementary strings from two
twos, in the same way as the proof that slice two-bridge knots are ribbon.  Both proofs speak of
the official pairs of dual strings.

## Main result

* `Published3.Links.ComplementaryStrings.isComplementary_iff`
-/

namespace Published3.Links.ComplementaryStrings

open Knot.SliceRibbon.Lisca

/-- **Complementary strings** are the strings of the continued fractions of `p / q` and of
`p / (p - q)`. -/
theorem isComplementary_iff {a b : List ℤ} :
    Greene.IsComplementary a b ↔ Published3.Lisca.IsDualPair a b := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ LiscaGrowPair.growPair_iff
  · induction h with
    | base => exact .base
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
  · induction h with
    | base => exact .base
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih

end Published3.Links.ComplementaryStrings
