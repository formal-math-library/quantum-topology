/-
Unit cycles at all diagrams matched to a nice diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.LeftLoops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Start
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Relabel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Nice
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.NearPuncture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Proofs.Code

/-!
# The start of the chain at a read code

A diagram matched in all curves to a nice one is nice and reads the same code with its circles
renumbered, whatever its complex structure and its chart at the puncture.  Glued to the left
piece of the code it has unit cycles, so these hold near the puncture of the nice diagram.

## Main results

* `FloerTheory.BorderedUniqueness.hasUnitCycle_of_readCode`: unit cycles at a matched diagram.
* `FloerTheory.BorderedUniqueness.hasUnitCycles_start`: unit cycles near the puncture.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.LoopExchange
  BorderedFloer.CurveClassification FloerAnalysis FloerAnalysis.CodeCells FloerTheory.DiagonalPiece
  FloerTheory.BorderedUniqueness.Mirror FloerTheory.BorderedMoves
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
  {L : AnalyticBorderedDiagram torusCircle.reverse}
  {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **A unit cycle at a diagram that reads the code**, its circles numbered in any way, over the
left piece of the code. -/
theorem hasUnitCycle_of_readCode (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL)
    {H : AnalyticBorderedDiagram torusCircle} (hH : IsNiceBordered H)
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) (π : Fin g ≃ Fin H.alphaCount)
    (τ : Fin (g + 1) ≃ Fin (H.alphaCount + 1))
    (hc : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge (Sum.map π id ∘ low) (τ ∘ up) P) :
    HasUnitCycle L H eL (unitMatrix N.idem N.δ) := by
  obtain ⟨α₁, β₁, pt₁, c₁, w₁, hcode₁, -, -, heL⟩ := hL.read
  obtain ⟨pt₂, c₂, w₂, hcode₂⟩ := hc
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  obtain ⟨n, e, a, b, edge', circ, P', σ, hG, hread, hleft, hright, -, hbs, hadm⟩ :=
    exists_gluedCode (α₁ := α₁) (β₁ := β₁) (α₂ := Equiv.refl _)
      (β₂ := finCongr (add_comm _ _)) (fun _ => rfl) (fun _ => rfl) hL.isLoopPairAt hcode₁
      (DiagonalPiece.isLoopCode (isLoopCode_exchange h₀) (up_exchangeEdge hup)) hL.nice
      hL.admissible (fun _ => rfl) (fun _ => rfl) (isLoopPairAt_iff.2 hγ) hcode₂
      (isLoopCode_relabel π h₀) hH
      (fun n hn hend hpos => isAdmissible_of_isNiceBordered H hH n hn hpos) hd
  obtain ⟨X, φ, hXi, hXδ, -, hφi, hφδ⟩ := exists_relabel π τ hi hδ
  intro _ _ _
  exact hasUnitCycle_of_code hi h₀ hup hδ hcode₁ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) heL
    hXi (isLoopCode_relabel π h₀) hXδ hcode₂ (α₂ := Equiv.refl _)
    (β₂ := finCongr (add_comm _ _)) (fun _ => rfl) (fun _ => rfl) (fun s => (hγ s).2.1) φ hφi hφδ
    hG hread hleft hright hbs hadm

/-- **The start.**  Near the puncture of a diagram that reads the code there are unit cycles
over its left piece, at every complex structure. -/
theorem hasUnitCycles_start {K : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → K.Surface} {low : Fin m → Fin K.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (K.alphaCount + 1)} (h : IsReadCode K γ p₀ edge low up P)
    {N : TypeD (BorderedGenerators p₀ low up)} (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) {L : AnalyticBorderedDiagram torusCircle.reverse}
    {eL : BorderedGenerators p₀ low up → L.Generator} (hL : IsLeftPiece L N hi edge P eL) :
    Glue.HoldsNearPuncture (fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ)) K := by
  refine ⟨univ, Filter.univ_mem, fun H e ha hb hc _ _ _ => ?_⟩
  obtain ⟨π, τ, -, -, hcode⟩ := exists_isBorderedCode_of_match h.code e ha hb
  exact hasUnitCycle_of_readCode h.loopCode h.up_edge hδ hL
    (isNiceBordered_of_match h.nice e ha hb hc) (isLoopPair_of_match h.loops e hc) π τ hcode

end FloerTheory.BorderedUniqueness

end
