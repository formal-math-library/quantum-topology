/-
The shift to renormalized degrees as half the framing number of a cable.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable

/-!
# The shift to renormalized degrees and framing numbers

The shift `FoamCat.KirbyColour.orientationShift` of a framed link is defined by the quadratic form
of its linking matrix.  It is half the framing number of the cables of the link.

## Main results

* `KhovanovStudies.KirbyShift.orientationShift_eq_framingNumber`
-/

open scoped Manifold ContDiff
open Lasagna.GlTwo

namespace KhovanovStudies.KirbyShift

/-- **The shift to renormalized degrees is half the framing number.**  Let a cable of a framed link
have `k.1 i` strands along the `i`-th component and `k.2 i` strands against it, and let `w` be its
framing number.  Then the shift at the class of the cable is `(w / 2, -(w / 2))`.  With one strand
along every component the cable is the link itself. -/
theorem orientationShift_eq_framingNumber {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube L.toLink) (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (k : (Fin n → ℕ) × (Fin n → ℕ)) :
    FoamCat.KirbyColour.orientationShift L (fun i => (k.1 i : ℤ) - k.2 i) =
      ((framingNumber (Lasagna.cable T k) : ℚ) / 2,
        -((framingNumber (Lasagna.cable T k) : ℚ) / 2)) := by
  rw [framingNumber_cable T hT]
  rfl

end KhovanovStudies.KirbyShift
