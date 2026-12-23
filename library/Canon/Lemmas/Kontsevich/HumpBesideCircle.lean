/-
The two normalisations of the Kontsevich integral on a hump beside a round circle.
-/
import Canon.Lemmas.Kontsevich.HumpBesideCircle.Link
import Canon.Lemmas.Kontsevich.MorseExtension

/-!
# A hump beside a round circle

On the two-component link `Kontsevich.humpBesideCircle` of the hump, with two maxima of the height,
and of a round circle, with one maximum, the final Kontsevich integral is the Kontsevich integral
divided by `Z(H) ^ 2` along the hump and by `Z(H)` along the round circle. The powers belong to the
circles: exchanging them gives another series.

## Main results

* `Kontsevich.finalIntegral_humpBesideCircle`, `Kontsevich.normalizedIntegral_humpBesideCircle`:
  the two normalisations of the Kontsevich integral of the link.
* `Kontsevich.finalIntegral_humpBesideCircle_ne`,
  `Kontsevich.normalizedIntegral_humpBesideCircle_ne`: exchanging the powers of the two circles
  changes the series.
-/

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The final integral of the hump beside a round circle: the Kontsevich integral of the link
divided by `Z(H) ^ 2` along the hump and by `Z(H)` along the round circle. -/
theorem finalIntegral_humpBesideCircle :
    finalIntegral humpBesideCircle = Completed.connectedSum 0 (Ring.inverse (integral hump) ^ 2)
      (Completed.connectedSum 1 (Ring.inverse (integral hump)) (integral humpBesideCircle)) := by
  rw [finalIntegral_of_isMorse isMorse_humpBesideCircle]
  have h0 : finalIntegral.numMaxima humpBesideCircle 0 = 2 := by
    rw [finalIntegral.numMaxima, numCritical_humpBesideCircle.1]
  have h1 : finalIntegral.numMaxima humpBesideCircle 1 = 1 := by
    rw [finalIntegral.numMaxima, numCritical_humpBesideCircle.2]
  change Completed.connectedSum 0 (_ ^ finalIntegral.numMaxima humpBesideCircle 0)
    (Completed.connectedSum 1 (_ ^ finalIntegral.numMaxima humpBesideCircle 1) _) = _
  rw [h0, h1, pow_one]
  rfl

/-- The normalised integral of the hump beside a round circle: the Kontsevich integral of the link
divided by `Z(H)` along the hump, and not changed along the round circle. -/
theorem normalizedIntegral_humpBesideCircle :
    normalizedIntegral humpBesideCircle =
      Completed.connectedSum 0 (Ring.inverse (integral hump)) (integral humpBesideCircle) := by
  rw [normalizedIntegral_of_isMorse isMorse_humpBesideCircle]
  have h0 : finalIntegral.numMaxima humpBesideCircle 0 - 1 = 1 := by
    rw [finalIntegral.numMaxima, numCritical_humpBesideCircle.1]
  have h1 : finalIntegral.numMaxima humpBesideCircle 1 - 1 = 0 := by
    rw [finalIntegral.numMaxima, numCritical_humpBesideCircle.2]
  change Completed.connectedSum 0 (_ ^ (finalIntegral.numMaxima humpBesideCircle 0 - 1))
    (Completed.connectedSum 1 (_ ^ (finalIntegral.numMaxima humpBesideCircle 1 - 1)) _) = _
  rw [h0, h1, pow_one, pow_zero, Completed.connectedSum_one]
  rfl

/-- The powers of `Z(H)` in the final integral belong to the circles: exchanging the powers of the
hump and of the round circle beside it gives another series. -/
theorem finalIntegral_humpBesideCircle_ne :
    finalIntegral humpBesideCircle ≠ Completed.connectedSum 0 (Ring.inverse (integral hump))
      (Completed.connectedSum 1 (Ring.inverse (integral hump) ^ 2)
        (integral humpBesideCircle)) := by
  rw [finalIntegral_humpBesideCircle]
  exact connectedSum_inverse_sq_ne hump (fun _ => rfl) (fun _ _ => rfl) _

/-- The powers of `Z(H)` in the normalised integral belong to the circles: dividing along the
round circle instead of the hump beside it gives another series. -/
theorem normalizedIntegral_humpBesideCircle_ne :
    normalizedIntegral humpBesideCircle ≠
      Completed.connectedSum 1 (Ring.inverse (integral hump)) (integral humpBesideCircle) := by
  rw [normalizedIntegral_humpBesideCircle]
  exact connectedSum_inverse_ne hump (fun _ => rfl) (fun _ _ => rfl) _

end Kontsevich

end
