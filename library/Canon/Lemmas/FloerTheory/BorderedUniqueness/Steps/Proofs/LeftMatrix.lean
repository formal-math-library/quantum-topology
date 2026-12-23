/-
Lemmas only: the matrix and the idempotents of a left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.MorphismQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# The matrix of a left piece

The coefficients at the idempotents of the structure square to zero and respect the idempotents of
the chosen generators, which are those of the structure shifted by one.

## Main results

* `FloerTheory.BorderedUniqueness.unitMatrix_mul_self`: the square.
* `FloerTheory.BorderedUniqueness.IsLeftPiece.isIdemCompatible`: the idempotents.
-/

open scoped Manifold
open Set BorderedFloer BorderedFloer.CodeGluing BorderedFloer.LoopExchange
  BorderedFloer.CurveClassification BorderedFloer.CurvePairing FloerTheory.DiagonalPiece
  FloerTheory.BorderedUniqueness.Mirror TorusAlgebra
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **The chord-free part of a structure squares to zero.** -/
theorem unitMatrix_mul_self {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) :
    unitMatrix N.idem N.δ * unitMatrix N.idem N.δ = 0 := by
  rw [← unitMatrix_mul isCompatible_δ, N.δ_mul_δ]
  ext x y
  simp only [unitMatrix, Matrix.zero_apply]
  split_ifs <;> simp [e₀, e₁]

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {L : AnalyticBorderedDiagram torusCircle.reverse} {N : TypeD (BorderedGenerators p₀ low up)}
  {hi : ∀ x, N.idem x = generatorIdem low x.1} {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **The chord-free part respects the idempotents** of the chosen generators. -/
theorem IsLeftPiece.isIdemCompatible (hL : IsLeftPiece L N hi edge P eL) :
    IsIdemCompatible (chosenIdem L eL) (chosenIdem L eL) (unitMatrix N.idem N.δ) := by
  obtain ⟨α, β, pt, c, w, h, -, -, heL⟩ := hL.read
  obtain ⟨φ, hφ, hocc⟩ := exists_generatorEquiv (α := α) (β := β) (π := Fin.revPerm) h
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hs : ∀ x, chosenIdem L eL x = N.idem x + 1 := fun x => by
    rw [chosenIdem, show eL x = φ (unitCapped hi x) from
      Subtype.ext ((heL x).trans (hφ _).symm), ← generatorIdem_unitCapped hi x]
    exact leftIdem_eq_add_one (hocc _ 0)
  exact fun x y hne => isIdemCompatible_unitMatrix isCompatible_δ x y fun he =>
    hne (by rw [hs, hs, he])

end FloerTheory.BorderedUniqueness

end
