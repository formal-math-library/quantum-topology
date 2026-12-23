/-
The structure of a nice diagram after a stabilisation.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Nice
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Existence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.LoopCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Nice
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Stabilisation

/-!
# The structure of a stabilised nice diagram

Shrinking the chart at the puncture leaves the code of a nice diagram as it is, and a
stabilisation in the region of the basepoint gives a nice diagram whose code has a homotopy
equivalent structure.

## Main results

* `FloerTheory.BorderedUniqueness.hasNiceStructure_of_baseStep`: the structure is kept.
-/

open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **A stabilisation of a nice diagram keeps the structure.** -/
theorem hasNiceStructure_of_baseStep {H K : AnalyticBorderedDiagram torusCircle} {G : Type}
    [Fintype G] [DecidableEq G] {N : TypeD G} (h : HasNiceStructure H N) (e : IsBaseStep H K) :
    HasNiceStructure K N := by
  obtain ⟨γ, m, p₀, edge, low, up, P, X, hr, hi, hδ, hNX⟩ := h
  obtain ⟨s, hs, ⟨e⟩⟩ := e
  -- shrinking leaves the surface, the curves and the code as they are
  let g : SurfaceMatch H (shrinkTo H hs) :=
    surfaceMatchOfSelf (A := (AlphaCurves.self H).shrink hs.1 hs.2)
      (B := (BetaCurves.self H).shrink hs.2) hs H.transverse
  have hg : ∀ s : Set H.Surface, g.map '' s = s := fun s => image_id s
  have hnice : IsNiceBordered (shrinkTo H hs) :=
    isNiceBordered_of_match hr.nice g ⟨Equiv.refl _, fun i => hg _⟩ ⟨Equiv.refl _, fun j => hg _⟩
      fun i => hg _
  have hγs : IsLoopPair (shrinkTo H hs) γ := isLoopPair_of_match hr.loops g fun i => hg _
  have hγK := Stabilised.isLoopPair_of_baseStabilisation e hγs
  obtain ⟨m', p₀', edge', low', up', P', hX'⟩ := exists_isBorderedCode K hγK
  obtain ⟨ι, r, hι⟩ :=
    Stabilised.exists_isCodeEmbedding_of_baseStabilisation e hγs hr.code hX'
  have he' : ∀ d, edge' (edge' d) = d := by
    obtain ⟨_, _, _, h⟩ := hX'
    exact fun d => (h.2.2.2.2.2.1 d).1
  obtain ⟨X', hi', hδ', hXX'⟩ := hι.exists_typeD hr.loopCode.edge_edge he' hi hδ
  have hsmall := hι.hasSmallFaces hr.loopCode.edge_edge he' hr.smallFaces
  obtain ⟨pt, c, w, h'⟩ := hX'
  have : T2Space K.Surface := RiemannSurface.toT2Space
  have hsys := Stabilised.isCurveSystem_of_isLoopPair hγK
  exact ⟨_, m', p₀', edge', low', up', P', X',
    { loops := hγK
      code := ⟨pt, c, w, h'⟩
      smallFaces := hsmall
      loopCode := Stabilised.isLoopCode_of_isCurveSystem h' hsys hsmall
      up_edge := Stabilised.up_edge_of_isCurveSystem h' hsys
      nice := Stabilised.isNiceBordered_of_baseStabilisation e hnice },
    hi', hδ', CurveExistence.isHomotopyEquivalent_trans hNX hXX'⟩

end FloerTheory.BorderedUniqueness

end
