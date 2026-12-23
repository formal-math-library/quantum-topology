/-
Lemmas only: unit cycles of a left piece under slides of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SplitCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Normalise
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.LeftMatrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.RangeInvariant
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Lower.BandSlide
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.LeftPieceMoves

/-!
# Slides of lower circles at a left piece

The left piece of a code is nice, its unit generators are different and shielded and every
admissible diagram has split counts, so unit cycles pass back along band slides, hence along slides
of lower circles.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LowerInvariant`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.inv_lower`: slides of lower circles.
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

/-- **Unit cycles pass along slides of lower circles.** -/
theorem inv_lower (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL) :
    IsLowerSlideInvariant L fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ) :=
  Lower.isLowerSlideInvariant_of_bandSlide (isRangeInvariant_hasUnitCycle eL _)
    (inv_translate h₀ hup hδ hL) (inv_finger h₀ hup hδ hL)
    (Lower.isBandSlideInvariant_hasUnitCycle hL.nice hL.injective hL.isShielded
      (unitMatrix_mul_self N) hL.isIdemCompatible fun _ hG hC => hL.hasSplitCounts h₀ hup hδ hG hC)

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
