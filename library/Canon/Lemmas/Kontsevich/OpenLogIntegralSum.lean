/-
The logarithm among open diagrams is additive on knots in any position.
-/
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition

/-!
# Additivity of `Kontsevich.openLogIntegral` for knots in any position

The logarithm is computed from a Morse position of the knot, and the connected sum relation only
depends on the isotopy classes, so additivity for Morse knots gives it for all knots.

## Main results

* `Kontsevich.openLogIntegral_eq_of_morsePosition`: a knot has the value of its Morse position.
* `Kontsevich.openLogIntegral_add_of_isConnectedSum`: additivity under connected sum.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open SkeinStructure.LoopExpansion

/-- The logarithm of a knot is that of its Morse position. -/
theorem openLogIntegral_eq_of_morsePosition
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    openLogIntegral K = openLogIntegral (framedLinkIntegral.morsePosition ⟨K, 0⟩).1 := by
  rw [openLogIntegral, openLogIntegral, normalizedOpenIntegral, normalizedOpenIntegral,
    framedLinkIntegral_mk_of_isMorse (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.2 0]
  rfl

/-- The logarithm is additive under connected sum, for knots in any position. -/
theorem openLogIntegral_add_of_isConnectedSum
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    openLogIntegral K = openLogIntegral K₁ + openLogIntegral K₂ := by
  rw [openLogIntegral_eq_of_morsePosition K, openLogIntegral_eq_of_morsePosition K₁,
    openLogIntegral_eq_of_morsePosition K₂]
  exact SkeinStructure.LoopExpansion.openLogIntegral_add_of_isConnectedSum
    (framedLinkIntegral.morsePosition ⟨K₁, 0⟩).2.2 (framedLinkIntegral.morsePosition ⟨K₂, 0⟩).2.2
    (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.2
    (h.congr (framedLinkIntegral.morsePosition ⟨K₁, 0⟩).2.1
      (framedLinkIntegral.morsePosition ⟨K₂, 0⟩).2.1
      (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.1)

end Kontsevich

end
