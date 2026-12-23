/-
The framed Kontsevich integral of a closed braid for a Drinfeld associator.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.Framed
import Canon.Lemmas.Kontsevich.ClosedBraid.FramedClosure
import Canon.Lemmas.StrandChord.ClosedPlat.Closure
import Canon.Lemmas.StrandChord.ClosedPlat.TurnSeries
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The framed integral of a closed braid through a Drinfeld associator

For a Drinfeld associator `φ` with parameter `1` the framed Kontsevich integral of a framed link
in `ℝ³` is, for any word whose framed closure the link is, the series of the closures of the
terms of the image of the word times the inverse of the zigzag on all strands.

## Main results

* `Kontsevich.framedLinkIntegral_eq_closures_evalChords`: for a closed braid with given cycles.
-/

open scoped Manifold
open StrandChord ChordDiagram Braid
open GradedCompletion (component)

noncomputable section

namespace Kontsevich

variable {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} {n k : ℕ}

/-- **The framed integral of a closed braid for a Drinfeld associator** `φ` with parameter `1`:
the series of the closures of the terms of the image of the word times the inverse of the zigzag
on all strands. -/
theorem framedLinkIntegral_eq_closures_evalChords (hKZ : IsAssociator ℂ kzAssociator)
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ)
    {w : List (Fin (n - 1) × Bool)} {f : Fin k → Fin n} {C : Link3 k}
    (hC : Braid.IsClosedBraidFrom w f C)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsotopicB C)
    (hw : ∀ c, L.framing c = ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c)))
    {comp : Fin n → Fin k} {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (hf : ∀ i, f i ∈ o i)
    (hcyc : ∀ i, (o i).map (strandPerm w) = (o i).rotate 1) (d : ℕ) :
    (framedLinkIntegral L d : Space ℂ k) = ChordAlgebra.closures ℂ comp o
      (component (ChordAlgebra.degreePart ℂ (Fin n)) d
        ((StrandChord.braidRep (isAssociator_evalChords hφ) n
            (BraidGroup.mk n (FreeGroup.mk w))).left.val *
          CompletedChordAlgebra.pull ℂ (fun _ => some 0)
            (Ring.inverse (zigzag ℂ (CompletedChordAlgebra.evalChords ℂ 1 φ))))) := by
  refine framedLinkIntegral_eq_closures_of_comb_eq hKZ (isAssociator_evalChords hφ)
    (CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike)
    (CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one)
    hC L hL hw ho hnd hf hcyc (fun d => ?_) d
  rw [StrandChord.Plat.comb_eq (StrandChord.isAssociator_evalChords_neg_one hφ)
    (isAssociator_evalChords hφ)]
  refine StrandChord.Plat.comb_platWord_reverse _ (isAssociator_evalChords hφ) ?_ w f ho hnd hf
    (fun i => ?_) d
  · rw [StrandChord.glue_turnAll_evalChords (-1) hφ.groupLike, neg_neg]
  · rw [← hcyc i, strandPerm_eq_toPerm_inv]
    rfl

end Kontsevich

end
