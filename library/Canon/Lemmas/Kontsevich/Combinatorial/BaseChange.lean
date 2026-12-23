/-
Change of coefficients in the combinatorial integral.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.StrandChord.ClosuresBaseChange

/-!
# The combinatorial integral and change of coefficients

The integral of a diagram is made from a series on three strands and from exponentials of half a
chord by cabling, products, gluing and closing, all of which commute with a change of
coefficients; so do the value at the hump and the normalised integral.

## Main results

* `Kontsevich.ParenthesizedDiagram.mapCoeff_combinatorialIntegral`.
* `Kontsevich.ParenthesizedDiagram.mapCoeff_normalizedCombinatorialIntegral`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open ChordDiagram (Space)

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k) {R S : Type*} [CommRing R] [Algebra ℚ R]
  [CommRing S] [Algebra ℚ S] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The element of a level commutes with change of coefficients. -/
theorem baseChange_value (φ : R →+* S)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) (l : Level.Shape) :
    baseChange φ (Level.Shape.value Φ l) = Level.Shape.value (baseChange φ Φ) l := by
  cases l with
  | @crossing pos t i hp =>
    simp only [Level.Shape.value]
    split_ifs with h hpos
    · exact baseChange_rMatrix φ _ _
    · exact congrArg (fun u : (CompletedChordAlgebra S _)ˣ => (u⁻¹).val)
        (Units.ext (baseChange_rMatrix φ _ _) :
          Units.map (baseChange φ).toMonoidHom (rMatrix R _ _) = rMatrix S _ _)
    · exact map_one _
  | @cap t i hp => exact map_one _
  | @cup t i hp => exact map_one _
  | @move rev t i A B C hp =>
    simp only [Level.Shape.value, baseChange_pull]
    cases rev
    · rfl
    · refine congrArg (pull S _) ?_
      have hu : IsUnit Φ := isUnit_of_component_zero_eq_one Φ h0
      have h' : baseChange φ Φ * baseChange φ (Ring.inverse Φ) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel Φ hu, map_one]
      exact (hu.map (baseChange φ)).mul_left_cancel
        (h'.trans (Ring.mul_inverse_cancel _ (hu.map (baseChange φ))).symm)

/-- **The integral commutes with change of coefficients.** -/
theorem mapCoeff_combinatorialIntegral (φ : R →+* S)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.mapCoeff φ (D.combinatorialIntegral Φ) =
      D.combinatorialIntegral (baseChange φ Φ) := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.mapCoeff_apply]
  show Space.mapCoeff φ (ChordAlgebra.closures R _ _ _) = ChordAlgebra.closures S _ _ _
  rw [ChordAlgebra.mapCoeff_closures, ← component_baseChange, composite, composite,
    CompletedChordAlgebra.baseChange_glue, map_list_prod, List.map_ofFn]
  congr 5
  funext j
  simp only [Function.comp_apply, levelValue, baseChange_pull, baseChange_value φ h0]

/-- The value at the hump commutes with change of coefficients. -/
theorem mapCoeff_humpValue (φ : R →+* S)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.mapCoeff φ (humpValue Φ) = humpValue (baseChange φ Φ) :=
  hump.mapCoeff_combinatorialIntegral φ h0

/-- **The normalised integral commutes with change of coefficients.** -/
theorem mapCoeff_normalizedCombinatorialIntegral (φ : R →+* S)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.mapCoeff φ (D.normalizedCombinatorialIntegral Φ) =
      D.normalizedCombinatorialIntegral (baseChange φ Φ) := by
  unfold normalizedCombinatorialIntegral
  induction List.finRange k with
  | nil => exact D.mapCoeff_combinatorialIntegral φ h0
  | cons c l ih =>
    rw [List.foldr_cons, List.foldr_cons, Space.Completed.mapCoeff_connectedSum, ih,
      Space.Completed.mapCoeff_pow, Space.Completed.mapCoeff_ringInverse φ _
        (humpValue_apply_zero h0),
      mapCoeff_humpValue φ h0]

end Kontsevich.ParenthesizedDiagram
