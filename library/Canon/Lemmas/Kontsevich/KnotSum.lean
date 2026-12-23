/-
The final and the normalised Kontsevich integral of a connected sum of knots, Morse or not.
-/
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Kontsevich.Sum.Final
import Canon.Lemmas.Knot.ConnectedSum

/-!
# The normalisations of the Kontsevich integral on a connected sum of knots

For Morse knots the final Kontsevich integral of a connected sum is the product of the final
integrals of the summands and of the integral of the hump, and the normalised integral is
multiplicative (`Kontsevich.finalIntegral_eq_of_isConnectedSum`,
`Kontsevich.normalizedIntegral_eq_mul_of_isConnectedSum`). Both normalisations are isotopy
invariants of knots, every knot is isotopic to a Morse knot, and the relation of connected sum
only depends on the isotopy classes, so the two formulas hold for all knots:

* `Knot.IsConnectedSum.finalIntegral_eq`;
* `Knot.IsConnectedSum.normalizedIntegral_eq_mul`.
-/

open scoped Manifold

noncomputable section

namespace Knot.IsConnectedSum

open Kontsevich

variable {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The final Kontsevich integral of a connected sum of two knots, Morse or not, is the product
of the final integrals of the two knots and of the Kontsevich integral of the hump. -/
theorem finalIntegral_eq (h : Knot.IsConnectedSum K₁ K₂ K) :
    finalIntegral K = integral hump * (finalIntegral K₁ * finalIntegral K₂) := by
  obtain ⟨J₁, e₁, m₁⟩ := K₁.exists_isotopic_isMorse
  obtain ⟨J₂, e₂, m₂⟩ := K₂.exists_isotopic_isMorse
  obtain ⟨J, e, m⟩ := K.exists_isotopic_isMorse
  rw [finalIntegral_eq_of_isotopicB e, finalIntegral_eq_of_isotopicB e₁,
    finalIntegral_eq_of_isotopicB e₂]
  exact finalIntegral_eq_of_isConnectedSum m₁ m₂ m (h.congr e₁ e₂ e)

/-- The normalised Kontsevich integral is multiplicative: on a connected sum of two knots, Morse
or not, it is the product of the normalised integrals of the two knots. -/
theorem normalizedIntegral_eq_mul (h : Knot.IsConnectedSum K₁ K₂ K) :
    normalizedIntegral K = normalizedIntegral K₁ * normalizedIntegral K₂ := by
  obtain ⟨J₁, e₁, m₁⟩ := K₁.exists_isotopic_isMorse
  obtain ⟨J₂, e₂, m₂⟩ := K₂.exists_isotopic_isMorse
  obtain ⟨J, e, m⟩ := K.exists_isotopic_isMorse
  rw [normalizedIntegral_eq_of_isotopicB e, normalizedIntegral_eq_of_isotopicB e₁,
    normalizedIntegral_eq_of_isotopicB e₂]
  exact normalizedIntegral_eq_mul_of_isConnectedSum m₁ m₂ m (h.congr e₁ e₂ e)

end Knot.IsConnectedSum

end
