/-
Invariance of the final framed Kontsevich integral of framed knots.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.Kontsevich.FinalKnotInvariant
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Completion

/-!
# The final framed Kontsevich integral of isotopic framed Morse knots

The lift of series of unframed chord diagrams to series of chord diagrams respects products and
inverses on one circle (`Canon.Lemmas.Kontsevich.FramedLift`). The final framed integral of a
knot `K` with framing number `w` is therefore the lift of its final Kontsevich integral times
`exp (w Θ / 2)`, and the invariance of the final integral of Morse knots gives that of the final
framed integral.

## Main results

* `Kontsevich.finalFramedIntegral_eq_toFramed_mul`: `I^fr(K) = I(K) · exp (w Θ / 2)` for a knot,
  both sides formed on the knot as it is given.
* `Kontsevich.finalFramedIntegral_eq_of_isotopic`: isotopic Morse knots with the same framing
  number have the same final framed integral.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- For a knot `K` with framing number `w` the final framed integral is the lift of the final
Kontsevich integral times `exp (w Θ / 2)`, both being formed on the knot as it is given:
`Z^fr(K) / Z^fr(H) ^ (c / 2) = (Z(K) / Z(H) ^ (c / 2)) · exp (w Θ / 2)`. -/
theorem finalFramedIntegral_eq_toFramed_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    finalFramedIntegral K w
      = framedIntegral.toFramed (finalIntegral.ofMorse K)
        * framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  have h1 : finalIntegral.ofMorse K
      = integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2) := by
    rw [mul_comm]
    rfl
  have h2 : framedIntegral hump 0 = framedIntegral.toFramed (integral hump) := by
    rw [framedIntegral_eq_mul]
    simp only [Pi.zero_apply, Int.cast_zero, zero_div]
    have h0 : framedIntegral.expTheta 0 = 1 := by
      funext d
      apply Subtype.ext
      change ((0 : ℂ) ^ d / (d.factorial : ℂ))
        • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
      rw [Space.Completed.one_apply]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      · rw [if_neg hd.ne', zero_pow hd.ne', zero_div, zero_smul]
    rw [h0, mul_one]
  rw [finalFramedIntegral_eq_mul, framedIntegral_eq_mul, h1, h2, framedIntegral.toFramed_mul,
    framedIntegral.toFramed_pow, framedIntegral.toFramed_ringInverse (isUnit_integral hump)]
  ring

/-- Isotopic Morse knots with the same framing number have the same final framed Kontsevich
integral. -/
theorem finalFramedIntegral_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') (w : Fin 1 → ℤ) :
    finalFramedIntegral K w = finalFramedIntegral K' w := by
  rw [finalFramedIntegral_eq_toFramed_mul, finalFramedIntegral_eq_toFramed_mul,
    finalIntegral.ofMorse_eq_of_isotopic hK hK' h]

end Kontsevich

end
