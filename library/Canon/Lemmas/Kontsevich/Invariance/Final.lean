/-
The final Kontsevich integral is an isotopy invariant of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.Assembly
import Canon.Lemmas.Kontsevich.Invariance.GenericIsotopy
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots
import Canon.Lemmas.Kontsevich.Invariance.MorseFamily
import Canon.Lemmas.Kontsevich.Invariance.BirthFactor

/-!
# Invariance of the final Kontsevich integral

The final Kontsevich integral takes the same value on isotopic Morse knots.  An isotopy between
Morse knots is replaced by a generic one (`exists_generic_isotopy`); along it the Kontsevich
integral is constant while the knot stays a Morse knot (`integral_eq_of_isMorse_family`), the
number of critical points is constant as well (`numCritical_eq_of_isMorse_family`), and a birth
of a pair of critical points multiplies the integral by a fixed series
(`exists_birth_factor_of`), which the normalisation by the integral of the hump cancels
(`finalIntegral_eq_of_isotopic_of`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The final Kontsevich integral takes the same value on isotopic Morse knots. -/
theorem finalIntegral_eq_of_isotopic {K K' : Knot3} (hK : K.IsMorse) (hK' : K'.IsMorse)
    (h : K.IsotopicB K') : finalIntegral K = finalIntegral K' :=
  finalIntegral_eq_of_isotopic_of
    (fun _ hF _ _ hab hM S hS => integral_eq_of_isMorse_family hF hab hM S hS)
    (fun _ hF _ _ hab hM => numCritical_eq_of_isMorse_family hF hab hM)
    (exists_birth_factor_of fun _ hF _ _ hab hM S hS =>
      integral_eq_of_isMorse_family hF hab hM S hS)
    (fun _ _ hA hB hAB => exists_generic_isotopy hA hB hAB) hK hK' h

end Invariance

end Kontsevich

end
