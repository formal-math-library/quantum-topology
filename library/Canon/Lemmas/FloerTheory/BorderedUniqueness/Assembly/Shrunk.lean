/-
Read codes of diagrams with shrunk charts.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Nice
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# Read codes under shrinking

A code read off a nice diagram is read, with the same loops, off the diagram with a smaller chart
at the puncture.

## Main results

* `FloerTheory.BorderedUniqueness.IsReadCode.shrinkTo`: the shrunk diagram reads the code.
-/

open scoped Manifold ContDiff
open Set BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedMoves
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **Shrinking keeps the read code.** -/
theorem IsReadCode.shrinkTo {K : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → K.Surface} {m : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin K.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (K.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsReadCode K γ p₀ edge low up P) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IsReadCode (BorderedUniqueness.shrinkTo K hs) γ p₀ edge low up P where
  loops := isLoopPair_of_match h.loops (surfaceMatchOfSelf
    (A := (AlphaCurves.self K).shrink hs.1 hs.2) (B := (BetaCurves.self K).shrink hs.2) hs
    K.transverse) fun _ => image_id _
  code := h.code
  smallFaces := h.smallFaces
  loopCode := h.loopCode
  up_edge := h.up_edge
  nice := isNiceBordered_shrinkTo h.nice (SurfaceMatch.refl K)
    ⟨Equiv.refl _, fun _ => image_id _⟩ ⟨Equiv.refl _, fun _ => image_id _⟩ (fun _ => image_id _) hs

end FloerTheory.BorderedUniqueness

end
