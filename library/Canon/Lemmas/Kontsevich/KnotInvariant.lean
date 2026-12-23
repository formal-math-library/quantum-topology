/-
The final and the normalised Kontsevich integral as isotopy invariants of all knots.
-/
import Canon.Lemmas.Kontsevich.FinalKnotInvariant
import Canon.Lemmas.Kontsevich.Invariance.Final
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.Universal

/-!
# The final Kontsevich integral of an arbitrary knot

The final Kontsevich integral of a knot that is not a Morse knot is the value of the quotient
`Z(K') / Z(H) ^ (c / 2)` on the Morse knots `K'` isotopic to it. Since this quotient is the same
for isotopic Morse knots (`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`), the value does
not depend on the Morse knot, and the final integral is an isotopy invariant of all knots. The
same holds for the normalised integral, which is the final one times the integral of the hump.

## Main results

* `Kontsevich.normalizedIntegral_eq_ofMorse_of_isotopic`,
  `Kontsevich.normalizedIntegral_eq_of_isotopicB`: the same for the normalised integral.
* `Kontsevich.normalizedIntegral_eq_integral_hump_mul`: for every knot the normalised integral is
  the integral of the hump times the final integral.
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram

/-- The quotient `Z(K) / Z(H) ^ (c / 2 - 1)` is the same for isotopic Morse knots. -/
theorem normalizedIntegral.ofMorse_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    normalizedIntegral.ofMorse K = normalizedIntegral.ofMorse K' := by
  rw [← normalizedIntegral_of_isMorse hK, ← normalizedIntegral_of_isMorse hK',
    normalizedIntegral_eq_mul_finalIntegral hK, normalizedIntegral_eq_mul_finalIntegral hK',
    Invariance.finalIntegral_eq_of_isotopic hK hK' h]

/-- The normalised Kontsevich integral of a knot is the quotient `Z(K') / Z(H) ^ (c / 2 - 1)`
formed on any Morse knot `K'` isotopic to it. -/
theorem normalizedIntegral_eq_ofMorse_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') (hK' : K'.IsMorse) :
    normalizedIntegral K = normalizedIntegral.ofMorse K' :=
  finalIntegral.extend_eq_of_forall fun _ hL hM =>
    normalizedIntegral.ofMorse_eq_of_isotopic hM hK' (hL.symm.trans h)

/-- Isotopic knots, Morse or not, have the same normalised Kontsevich integral. -/
theorem normalizedIntegral_eq_of_isotopicB
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : normalizedIntegral K = normalizedIntegral K' :=
  finalIntegral.extend_eq_of_isotopic
    (fun _ _ h₁ h₂ h₁₂ => normalizedIntegral.ofMorse_eq_of_isotopic h₁ h₂ h₁₂) h

/-- For every knot, Morse or not, the normalised Kontsevich integral is the integral of the hump
times the final Kontsevich integral. -/
theorem normalizedIntegral_eq_integral_hump_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    normalizedIntegral K = integral hump * finalIntegral K := by
  obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
  rw [normalizedIntegral_eq_of_isotopicB h, finalIntegral_eq_of_isotopicB h,
    normalizedIntegral_eq_mul_finalIntegral hK']

end Kontsevich
