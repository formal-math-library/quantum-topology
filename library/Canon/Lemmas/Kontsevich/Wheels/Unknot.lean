/-
The final framed Kontsevich integral of a Morse unknot with framing zero is the inverse of the
integral of the hump, regarded as a series of framed chord diagrams.
-/
import Canon.Lemmas.Kontsevich.HumpUnique
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.FinalKnotInvariant
import Canon.Lemmas.Kontsevich.FramedKnotInvariant

/-!
# The final framed Kontsevich integral of the unknot

The passage `Kontsevich.framedIntegral.toFramed` from series of unframed chord diagrams on a
circle to series of chord diagrams respects products, powers and inverses
(`Kontsevich.framedIntegral.toFramed_mul` and its companions).  For a Morse knot
with framing zero the final framed integral is therefore the image of the final integral
(`Kontsevich.finalFramedIntegral_zero`).  The final integral of a knot isotopic to the unknot is
that of the hump, which is `Z(H) / Z(H)² = Z(H)⁻¹`; hence

`I^fr(O) = (toFramed Z(H))⁻¹`

for every Morse knot `O` isotopic to the unknot, with framing zero
(`Kontsevich.finalFramedIntegral_eq_inverse_of_isotopic_unknot`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Invariance

/-- The series `exp (0 · Θ)` is the unit. -/
theorem framedIntegral.expTheta_zero : framedIntegral.expTheta 0 = 1 := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.one_apply]
  change ((0 : ℂ) ^ d / (d.factorial : ℂ))
    • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
  rcases d with _ | d
  · rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, if_pos rfl]
  · rw [zero_pow (Nat.succ_ne_zero d), zero_div, zero_smul, if_neg (Nat.succ_ne_zero d)]

/-- The framed Kontsevich integral of a knot with framing zero is its Kontsevich integral,
regarded as a series of framed chord diagrams. -/
theorem framedIntegral_zero (K : Knot3) :
    framedIntegral K 0 = framedIntegral.toFramed (integral K) := by
  rw [framedIntegral_eq_mul]
  change _ * framedIntegral.expTheta (((0 : ℤ) : ℂ) / 2) = _
  rw [Int.cast_zero, zero_div, framedIntegral.expTheta_zero, mul_one]

/-- For a Morse knot with framing zero the final framed Kontsevich integral is the final
Kontsevich integral, regarded as a series of framed chord diagrams. -/
theorem finalFramedIntegral_zero {K : Knot3} (hK : K.IsMorse) :
    finalFramedIntegral K 0 = framedIntegral.toFramed (finalIntegral K) := by
  rw [finalFramedIntegral_eq_mul, framedIntegral_zero, framedIntegral_zero,
    ← framedIntegral.toFramed_ringInverse (isUnit_integral hump), ← framedIntegral.toFramed_pow,
    ← framedIntegral.toFramed_mul, finalIntegral_knot hK]

/-- The final Kontsevich integral of a knot isotopic to the unknot is the inverse of the integral
of the hump. -/
theorem finalIntegral_of_isotopicB_unknot {K : Knot3} (hO : K.IsotopicB Knot.unknot) :
    finalIntegral K = Ring.inverse (integral hump) := by
  rw [finalIntegral_eq_of_isotopicB (hO.trans unknot_isotopic_hump),
    finalIntegral_knot isMorse_hump, numCritical_hump]
  have h := inverse_integral_hump_mul
  calc integral hump * Ring.inverse (integral hump) ^ (4 / 2)
      = Ring.inverse (integral hump) * (Ring.inverse (integral hump) * integral hump) := by
        norm_num
        ring
    _ = Ring.inverse (integral hump) := by rw [h, mul_one]

/-- **Reduction of the Wheels formula to the hump.** The final framed Kontsevich integral of a
Morse knot isotopic to the unknot, with framing zero, is the inverse of the Kontsevich integral of
the hump, regarded as a series of framed chord diagrams. -/
theorem finalFramedIntegral_eq_inverse_of_isotopic_unknot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    finalFramedIntegral K 0 = Ring.inverse (framedIntegral.toFramed (integral hump)) := by
  rw [finalFramedIntegral_zero hK, finalIntegral_of_isotopicB_unknot hO,
    framedIntegral.toFramed_ringInverse (isUnit_integral hump)]

end Kontsevich

end
