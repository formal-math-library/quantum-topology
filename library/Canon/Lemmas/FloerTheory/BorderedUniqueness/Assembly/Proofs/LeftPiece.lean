/-
The left piece of a read code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.ReadCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Proofs.Exists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# Left pieces exist

The capped mirrored code of a realisable code is realisable, so it is read off a nice admissible
diagram of the reversed circle, whose generators are those of the code.  A code read off a nice
diagram is realisable, so it has a left piece.

## Main results

* `FloerTheory.BorderedUniqueness.exists_leftPiece_of_realisable`: the left piece of such a code.
* `FloerTheory.BorderedUniqueness.exists_leftPiece`: that of a code read off a nice diagram.
-/

open Set BorderedFloer BorderedFloer.CodeGluing BorderedFloer.LoopExchange FloerTheory.DiagonalPiece
  FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The left piece of a realisable code. -/
theorem exists_leftPiece_of_realisable (h : IsRealisableCode p₀ edge low up P)
    (N : TypeD (BorderedGenerators p₀ low up)) (hi : ∀ x, N.idem x = generatorIdem low x.1) :
    ∃ (L : AnalyticBorderedDiagram torusCircle.reverse)
      (eL : BorderedGenerators p₀ low up → L.Generator), IsLeftPiece L N hi edge P eL := by
  obtain ⟨L, hg, pt, c, w, hnice, hadm, hw, hcode, hchart, -⟩ :=
    exists_realisation (isRealisableCode_cappedExchange h)
  obtain ⟨φ, hφ, -⟩ := exists_generatorEquiv (α := finCongr hg)
    (β := finCongr (by omega)) (π := Fin.revPerm) hcode (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  exact ⟨L, fun x => φ (unitCapped hi x),
    { nice := hnice
      admissible := hadm
      read := ⟨finCongr hg, finCongr (by omega), pt, c, w, hcode, hw, hchart,
        fun x => hφ (unitCapped hi x)⟩ }⟩

/-- **The left piece of a read code.** -/
theorem exists_leftPiece {K : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → K.Surface} {low : Fin m → Fin K.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (K.alphaCount + 1)} (h : IsReadCode K γ p₀ edge low up P)
    (N : TypeD (BorderedGenerators p₀ low up)) (hi : ∀ x, N.idem x = generatorIdem low x.1) :
    ∃ (L : AnalyticBorderedDiagram torusCircle.reverse)
      (eL : BorderedGenerators p₀ low up → L.Generator), IsLeftPiece L N hi edge P eL :=
  exists_leftPiece_of_realisable (isRealisableCode_of_isReadCode h) N hi

end FloerTheory.BorderedUniqueness

end
