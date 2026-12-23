/-
Lemmas only: unit cycles of a left piece under translates and fingers.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SplitCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.LeftMatrix
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.FingerInvariant

/-!
# Translates and fingers at a left piece

The left piece of a code is admissible and nice, its unit generators are different and shielded
and every node has split counts, so unit cycles see neither small translates nor small fingers.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftPieceMoves`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.inv_translate`: translates.
* `FloerTheory.BorderedUniqueness.inv_finger`: fingers.
-/

open Set BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {L : AnalyticBorderedDiagram torusCircle.reverse} {N : TypeD (BorderedGenerators p₀ low up)}
  {hi : ∀ x, N.idem x = generatorIdem low x.1} {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **Unit cycles do not see small translates.** -/
theorem inv_translate (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL) :
    IsTranslateInvariant L fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ) :=
  isTranslateInvariant_hasUnitCycle hL.admissible hL.nice hL.injective hL.isShielded
    (unitMatrix_mul_self N) hL.isIdemCompatible fun h _ =>
      hL.hasSplitCounts h₀ hup hδ (isAdmissible_gluedDiagram h) (isAdmissible_cappedDiagram h)

/-- **Unit cycles do not see small fingers.** -/
theorem inv_finger (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL) :
    IsFingerInvariant L fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ) :=
  isFingerInvariant_hasUnitCycle hL.admissible hL.nice hL.injective hL.isShielded
    (unitMatrix_mul_self N) hL.isIdemCompatible fun h _ =>
      hL.hasSplitCounts h₀ hup hδ (isAdmissible_gluedDiagram h) (isAdmissible_cappedDiagram h)

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
