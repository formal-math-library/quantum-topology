/-
The sheet of the plumbing model compressed along each of the two discs.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Model

/-!
# The two compressed sheets

Compressed along the first disc the sheet loses the first band and gets two parallel copies of the
disc, with their boundaries on the two edges of the band.  What is left of the second band is a
strip with its ends on the knot.  Likewise for the second disc.

## Main definitions

* `firstStrip`, `secondStrip`: each band without the inside of the other one.
* `surgery`: the knot, a strip and two rectangles in space and time.
* `firstSurgery`, `secondSurgery`: the sheet compressed along the first and the second disc.
-/

open Set

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The first band without the inside of the second one. -/
def firstStrip : Set (ℂ × ℝ) := {p | p ∈ firstBand ∧ (p.2 = 0 → 1 ≤ |p.1.re|)}

/-- The second band without the inside of the first one. -/
def secondStrip : Set (ℂ × ℝ) := {p | p ∈ secondBand ∧ (p.2 = 0 → 1 ≤ |p.1.im|)}

/-- The knot at the times from `0` to `1`, the strip `s` at the time `1`, and the two rectangles
`c = ± 1`, `0 ≤ h`, pushed to the times `1 + h`. -/
def surgery (s : Set (ℂ × ℝ)) (c h : ℂ × ℝ → ℝ) : Set (ℂ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ knot ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} ∪ {p | (p.1, p.2.1) ∈ s ∧ p.2.2 = 1} ∪
    {p | |c (p.1, p.2.1)| = 1 ∧ 0 ≤ h (p.1, p.2.1) ∧ p.2.2 = 1 + h (p.1, p.2.1)}

/-- The sheet compressed along the first disc, at the full width of the first band. -/
def firstSurgery : Set (ℂ × ℝ × ℝ) := surgery secondStrip (fun p => (firstCoord p).im) firstDepth

/-- The sheet compressed along the second disc, at the full width of the second band. -/
def secondSurgery : Set (ℂ × ℝ × ℝ) := surgery firstStrip (fun p => p.1.re) secondDepth

end FurtherProofs.HaydenSundberg.Plumbing

end
