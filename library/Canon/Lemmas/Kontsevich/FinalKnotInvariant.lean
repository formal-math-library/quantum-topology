/-
The final Kontsevich integral as an isotopy invariant of all knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.Final
import Canon.Lemmas.Kontsevich.MorseExtension

/-!
# The final Kontsevich integral on all knots

The quotient that defines the final integral on Morse knots agrees on isotopic ones, so its
extension to all knots is constant on isotopy classes.

## Main results

* `Kontsevich.finalIntegral_eq_ofMorse_of_isotopic`: a knot has the value of an isotopic Morse knot.
* `Kontsevich.finalIntegral_eq_of_isotopicB`: isotopic knots have equal final integrals.
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram

/-- The quotient `Z(K) / Z(H) ^ (c / 2)` is the same for isotopic Morse knots. -/
theorem finalIntegral.ofMorse_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    finalIntegral.ofMorse K = finalIntegral.ofMorse K' := by
  rw [← finalIntegral_of_isMorse hK, ← finalIntegral_of_isMorse hK']
  exact Invariance.finalIntegral_eq_of_isotopic hK hK' h

/-- The final Kontsevich integral of a knot is the quotient `Z(K') / Z(H) ^ (c / 2)` formed on any
Morse knot `K'` isotopic to it. -/
theorem finalIntegral_eq_ofMorse_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') (hK' : K'.IsMorse) : finalIntegral K = finalIntegral.ofMorse K' :=
  finalIntegral.extend_eq_of_forall fun _ hL hM =>
    finalIntegral.ofMorse_eq_of_isotopic hM hK' (hL.symm.trans h)

/-- Isotopic knots, Morse or not, have the same final Kontsevich integral. -/
theorem finalIntegral_eq_of_isotopicB
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : finalIntegral K = finalIntegral K' :=
  finalIntegral.extend_eq_of_isotopic
    (fun _ _ h₁ h₂ h₁₂ => finalIntegral.ofMorse_eq_of_isotopic h₁ h₂ h₁₂) h

end Kontsevich
