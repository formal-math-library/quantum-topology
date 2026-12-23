/-
The normalised Kontsevich integral of a connected sum of Morse knots is the product of the
normalised integrals of the summands.
-/
import Canon.Lemmas.Kontsevich.Invariance.Final
import Canon.Lemmas.Kontsevich.Sum.Integral
import Canon.Lemmas.Kontsevich.Sum.Position

/-!
# The Kontsevich integral of a connected sum

If the knot `K` is a connected sum of the knots `K₁` and `K₂` (`Knot.IsConnectedSum`), the three
knots are isotopic to Morse knots `J`, `J₁`, `J₂` such that `J` follows `J₂` above a level and
`J₁` below it (`Kontsevich.Invariance.exists_isSum_of_isConnectedSum`).  For these the Kontsevich
integral of `J` is the product of the Kontsevich integrals of `J₁` and `J₂`, and the height has
two critical points fewer on `J` than on `J₁` and `J₂` together
(`Kontsevich.integral_eq_mul_of_isSum`, `Kontsevich.numCritical_add_two_of_isSum`).  The final
integral is an invariant of Morse knots (`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`),
so for Morse knots `K`, `K₁`, `K₂`:

* `Kontsevich.finalIntegral_eq_of_isConnectedSum`: the final integral of `K` is the product of
  the final integrals of `K₁` and `K₂` and of the Kontsevich integral of the hump;
* `Kontsevich.normalizedIntegral_eq_mul_of_isConnectedSum`: the normalised integral of `K` is
  the product of the normalised integrals of `K₁` and `K₂`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Invariance

variable {K₁ K₂ K : Knot3}

/-- The final Kontsevich integral of a connected sum of Morse knots is the product of the final
integrals of the two summands and of the Kontsevich integral of the hump. -/
theorem finalIntegral_eq_of_isConnectedSum (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse) (hK : K.IsMorse)
    (hsum : Knot.IsConnectedSum K₁ K₂ K) :
    finalIntegral K = integral hump * (finalIntegral K₁ * finalIntegral K₂) := by
  obtain ⟨Jl, Ju, J, M, U, L, p, q, h, e₁, e₂, e₀, hMl, hMu, hM, hPM, hPU, hPL, -, -, -, hS⟩ :=
    exists_isSum_of_isConnectedSum hsum
  rw [← finalIntegral_eq_of_isotopic hM hK e₀, ← finalIntegral_eq_of_isotopic hMl h₁ e₁,
    ← finalIntegral_eq_of_isotopic hMu h₂ e₂,
    finalIntegral_eq_of_isSum hM hMu hMl hPM hPU hPL hS, mul_comm (finalIntegral Ju)]

/-- **The normalised Kontsevich integral is multiplicative.**  The normalised Kontsevich
integral of a connected sum of Morse knots is the product of the normalised integrals of the two
summands. -/
theorem normalizedIntegral_eq_mul_of_isConnectedSum (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse)
    (hK : K.IsMorse) (hsum : Knot.IsConnectedSum K₁ K₂ K) :
    normalizedIntegral K = normalizedIntegral K₁ * normalizedIntegral K₂ := by
  rw [normalizedIntegral_eq_mul_finalIntegral hK, normalizedIntegral_eq_mul_finalIntegral h₁,
    normalizedIntegral_eq_mul_finalIntegral h₂,
    finalIntegral_eq_of_isConnectedSum h₁ h₂ hK hsum]
  ring

end Kontsevich

end
