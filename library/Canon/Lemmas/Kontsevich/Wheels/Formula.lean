import Canon.Kontsevich.Framed
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Wheeling
import Canon.Knot.Standard
import Canon.StrandChord.Associator
import Canon.StrandChord.KZAssociator
import Canon.Lemmas.Jacobi.Wheeling.WheelsClosure
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Kontsevich.Wheels.ZigzagDeframe
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The Wheels formula for Morse unknots, as a lemma

The final framed Kontsevich integral of a Morse knot isotopic to the plane circle, with framing
zero, read as a series of closed Jacobi diagrams, is the symmetrization of the wheels element.
The lemmas from which the two ingredients are assembled are collected here, so that files of
tests and of counter-proofs can use the formula: the Knizhnik–Zamolodchikov associator is an
associator (`StrandChord.kzAssociator_isAssociator`), and the closure of the inverse of the
zigzag of an associator is the symmetrized wheels element.

## Main results

* `Kontsevich.ofCompletedChordSpace_finalFramedIntegral_eq_wheels`: the Wheels formula.
-/

open scoped Manifold

namespace Kontsevich

open StrandChord CompletedChordAlgebra ChordDiagram

/-- The final framed Kontsevich integral of a Morse knot isotopic to the plane circle, with
framing zero, is the closure of the inverse of the zigzag of the Knizhnik–Zamolodchikov
associator, a series of chord diagrams on a circle. -/
theorem finalFramedIntegral_eq_circleClosure_inverse_zigzag
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    finalFramedIntegral K 0 = circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) := by
  have hΦ : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  have hu : IsUnit (zigzag ℂ kzAssociator) := isUnit_zigzag hΦ
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot K hK hO, integral_hump_eq_comb hΦ]
  have hC := Plat.comb_humpWord hΦ
  rw [show Plat.humpWord = Plat.platWord [((0 : Fin (2 - 1)), true)] from rfl] at hC
  rw [hC, toFramed_toReduced_circleClosure_zigzag]
  have h1 : circleClosure ℂ (zigzag ℂ kzAssociator) *
      circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) = 1 := by
    rw [← circleClosure_mul, Ring.mul_inverse_cancel _ hu, circleClosure_one]
  have hu' : IsUnit (circleClosure ℂ (zigzag ℂ kzAssociator)) := IsUnit.of_mul_eq_one _ h1
  calc Ring.inverse (circleClosure ℂ (zigzag ℂ kzAssociator))
      = Ring.inverse (circleClosure ℂ (zigzag ℂ kzAssociator)) *
          (circleClosure ℂ (zigzag ℂ kzAssociator) *
            circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator))) := by rw [h1, mul_one]
    _ = circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]

/-- The Wheels formula: the final framed Kontsevich integral of a Morse knot isotopic to the
plane circle, with framing zero, read as a series of closed Jacobi diagrams, is the
symmetrization of the wheels element. -/
theorem ofCompletedChordSpace_finalFramedIntegral_eq_wheels
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral K 0)
      = Jacobi.completedSymmetrization ℂ (Jacobi.wheelsElement ℂ) := by
  have hΦ : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  rw [finalFramedIntegral_eq_circleClosure_inverse_zigzag K hK hO]
  exact Jacobi.ofCompletedChordSpace_circleClosure_eq ℂ _ (component_zero_inverse_zigzag hΦ)
    fun m d => closurePerm_pull_inverse_zigzag_mul_exp hΦ m d

end Kontsevich
