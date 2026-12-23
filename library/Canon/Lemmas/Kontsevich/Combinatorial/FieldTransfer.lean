/-
Transfer of the invariance of the normalised combinatorial integral between coefficient fields.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.BaseChange
import Canon.Lemmas.StrandChord.BaseChange

/-!
# Independence of the associator and transfer between coefficients

When the unframed image of the integral of a diagram and of the value at the hump do not depend
on the associator, neither does the unframed image of the normalised integral.  Then two diagrams
with the same self-writhes have the same normalised integral over every field of characteristic
zero as soon as their unframed images agree over `ℂ`: an associator with rational coefficients
carries the equality down to `ℚ` and up to the field.

## Main results

* `Kontsevich.ParenthesizedDiagram.toReduced_normalizedCombinatorialIntegral_eq`.
* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_of_complex`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open ChordDiagram (Space)

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The unframed image of the normalised integral is the same for two series when the unframed
images of the integral and of the value at the hump are. -/
theorem toReduced_normalizedCombinatorialIntegral_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h0' : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ' = 1)
    (hD : Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
      Space.Completed.toReduced R k (D.combinatorialIntegral Φ'))
    (hν : Space.Completed.toReduced R 1 (humpValue Φ) =
      Space.Completed.toReduced R 1 (humpValue Φ')) :
    Space.Completed.toReduced R k (D.normalizedCombinatorialIntegral Φ) =
      Space.Completed.toReduced R k (D.normalizedCombinatorialIntegral Φ') := by
  rw [D.toReduced_normalizedCombinatorialIntegral h0, D.toReduced_normalizedCombinatorialIntegral h0',
    hD, hν]

/-- **Transfer to fields of characteristic zero.**  Two diagrams with the same self-writhes,
whose unframed normalised integrals do not depend on the associator over `K` and agree over `ℂ`
for every associator, have the same normalised integral over `K`. -/
theorem normalizedCombinatorialIntegral_eq_of_complex {K : Type*} [Field K] [CharZero K]
    (D' : ParenthesizedDiagram k) {Φ : CompletedChordAlgebra K (Fin 3)} (hA : IsAssociator K Φ)
    (h1 : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare K Φ)
    (hw : ∀ c, D.selfWrithe c = D'.selfWrithe c)
    (hD : ∀ Φ', IsAssociator K Φ' →
      Space.Completed.toReduced K k (D.normalizedCombinatorialIntegral Φ') =
        Space.Completed.toReduced K k (D.normalizedCombinatorialIntegral Φ))
    (hD' : ∀ Φ', IsAssociator K Φ' →
      Space.Completed.toReduced K k (D'.normalizedCombinatorialIntegral Φ') =
        Space.Completed.toReduced K k (D'.normalizedCombinatorialIntegral Φ))
    (hC : ∀ Ψ, IsAssociator ℂ Ψ →
      Space.Completed.toReduced ℂ k (D.normalizedCombinatorialIntegral Ψ) =
        Space.Completed.toReduced ℂ k (D'.normalizedCombinatorialIntegral Ψ)) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ := by
  obtain ⟨Φ₀, h₀⟩ := exists_isAssociator_rat
  have hrat : Space.Completed.toReduced ℚ k (D.normalizedCombinatorialIntegral Φ₀) =
      Space.Completed.toReduced ℚ k (D'.normalizedCombinatorialIntegral Φ₀) := by
    obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
    refine ChordDiagram.Completed.mapCoeff_algebraMap_injective ρ hρ ?_
    simp only [← Space.Completed.toReduced_mapCoeff,
      mapCoeff_normalizedCombinatorialIntegral _ _ h₀.component_zero]
    exact hC _ (h₀.baseChange _)
  refine D.normalizedCombinatorialIntegral_eq_of_toReduced_eq D' hA.component_zero h1 hΦ
    hA.component_zero h1 hΦ hw ?_
  rw [← hD _ (h₀.baseChange (algebraMap ℚ K)), ← hD' _ (h₀.baseChange (algebraMap ℚ K)),
    ← mapCoeff_normalizedCombinatorialIntegral _ _ h₀.component_zero,
    ← mapCoeff_normalizedCombinatorialIntegral _ _ h₀.component_zero,
    Space.Completed.toReduced_mapCoeff, Space.Completed.toReduced_mapCoeff, hrat]

end Kontsevich.ParenthesizedDiagram
