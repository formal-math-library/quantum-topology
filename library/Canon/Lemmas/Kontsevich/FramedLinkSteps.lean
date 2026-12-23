import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.FramedLinkInvariant

/-!
# The integral of a framed link, step by step

The normalised framed Kontsevich integral of Le and Murakami is often built from the unframed
integral: divide it on each component by the power of the integral of the hump that counts the
maxima, lift the quotient to chord diagrams modulo the four-term relations only, and multiply by
`exp (w i Θ / 2)` on each component, where `w i` is the framing number and `Θ` the isolated chord.
`Kontsevich.framedLinkIntegral` lifts first and divides afterwards; both give the same series.

## Main result

* `Kontsevich.framedLinkIntegral_eq_foldr_toFramed`.
-/

open scoped Manifold

namespace Kontsevich

/-- The integral of a framed link is the final integral of the underlying link, lifted to framed
chord diagrams, with `exp (w i Θ / 2)` joined to the `i`-th circle, `w i` the framing number. -/
theorem framedLinkIntegral_eq_foldr_toFramed {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    framedLinkIntegral L = (List.finRange k).foldr
      (fun i y => ChordDiagram.Space.Completed.connectedSum i
        (framedIntegral.expTheta ((L.framing i : ℂ) / 2)) y)
      (framedIntegral.toFramed (finalIntegral L.toLink)) := by
  rw [framedLinkIntegral, finalFramedIntegral_eq_foldr_toFramed,
    LinkInvariance.finalIntegral_eq_of_isotopic (framedLinkIntegral.morsePosition L).2.1,
    finalIntegral_of_isMorse (framedLinkIntegral.morsePosition L).2.2]

end Kontsevich
