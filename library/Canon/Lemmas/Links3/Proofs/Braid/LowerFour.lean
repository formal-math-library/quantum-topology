import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Families
import Canon.Lemmas.Links3.Proofs.Braid.BraidStrands

/-!
# The braids of the first four of six strands

The proof about the ribbon two-bridge knots performs a braid of four strands on the first four of
six strands.  This is the standard inclusion of the braid groups, in the presentation of the braid
group that the proof uses.

## Main results

* `Published3.Links.LowerFour.lowerFour_eq`: the two inclusions agree.
-/

namespace Published3.Links.LowerFour

open Bridge.Braid

/-- **The first four of six strands.** A braid of the first four of six strands is the image of the
braid of four strands under the standard inclusion. -/
theorem lowerFour_eq (β : Braid.BraidGroup 4) :
    Canon.TwoBridgeRibbon.lowerFour (groupEquiv 4 β) =
      groupEquiv 6 (Published3.Braid.inclusion (by norm_num) β) :=
  BraidStrands.shift_eq 0 (by norm_num) β

end Published3.Links.LowerFour
