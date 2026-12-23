/-
The homology of the family of a stage against that of the factors of its diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.LayerStates
import Canon.Lemmas.FoamCategories.Comparison.StageCut
import Canon.Lemmas.FoamCategories.Comparison.StageDiagram
import Canon.Lemmas.FoamCategories.Comparison.StageTurns
import Canon.Lemmas.FoamCategories.Comparison.ZeroBlocks

/-!
# The homology of a stage

With its labels `n` cut and its turns left out the family of a stage is the normal form of the
diagram beside blocks of zero rows.  Each label `n` between the layers stands for one block on the
side of the stage, each of the `s` labels of the stage for one on the side of the diagram, and the
shifts of the pairs of turns cancel.

* `FoamCat.nonempty_stageFamily_equiv_colouredKR`: **the comparison**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {n : ℕ} {k : Type} [Field k] [CharZero k]
  {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}

/-- **The family of the stage `s` of a forward diagram**, copied for the rows of a straight web
of one label `n` for each label `n` between its layers, has the homology of the factors of the
diagram in both parities, copied for these and for the rows of the `s` labels of the stage. -/
theorem nonempty_stageFamily_equiv_colouredKR (s : ℕ) (D : LinkDiagram n)
    (hfs : FitsStage s D.1) (hfw : ∀ l ∈ D.1, IsForwardLayer l)
    (hL : 0 < (stageLayers s D.1).length)
    (hf : ∀ i : Fin (stageLayers s D.1).length,
      ∃ t : TokenLayer.State (stageLayers s D.1)[(i : ℕ)], TokenLayer.Fitting _ t)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) (i j : ℤ) :
    let W := straightWeb (List.replicate
      (Fintype.card (NoneMark (stageTokens s []) (stageLayers s D.1))) n)
    let S := straightWeb (List.replicate s n)
    Nonempty
      ((∀ (w : Finset (Fin W.numRows)) ε,
          totalHomology (mappedFamily n χ (killEnds k
              (endColour ((stageTokens s []).map tokenLabel) ((stageTokens s []).map tokenLabel))
              (innerColour (stageTokens s []) (stageLayers s D.1))).toRingHom
            (stagePlaces (isTokenPath_stageLayers D.2 hfs) hL hf k n))
            MarkedWeb.varDegree ε i (j - W.genDegree n w)) ≃ₗ[k]
        ∀ (w : Finset (Fin W.numRows)) (q : Finset (Fin S.numRows)),
          totalHomology (listFamily (factors k D χ)) MarkedWeb.varDegree 0 i
              (j - W.genDegree n w - S.genDegree n q) ×
            totalHomology (listFamily (factors k D χ)) MarkedWeb.varDegree 1 i
              (j - W.genDegree n w - S.genDegree n q)) := by
  intro W S
  have hnone : ∀ t ∈ stageTokens s ([] : List (Strand n)), t = none := fun t ht => by
    simp [stageTokens] at ht
    exact ht.2
  have hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ stageLayers s D.1 →
      x.forward = true ∧ y.forward = true := fun p x y o q hm => by
    obtain ⟨p', q', hl⟩ := mem_stageLayers_cross hm
    exact hfw _ hl
  let h := isTokenPath_stageLayers D.2 hfs
  obtain ⟨C⟩ := exists_stageChains h hfwd hnone hnone
  let F := mappedFamily n χ (killEnds k
      (endColour ((stageTokens s []).map tokenLabel) ((stageTokens s []).map tokenLabel))
      (innerColour (stageTokens s []) (stageLayers s D.1))).toRingHom
    (stagePlaces h hL hf k n)
  obtain ⟨hF, hH⟩ := sameTotal_congr (F := F) (F' := listFamily (List.ofFn F))
    List.length_ofFn.symm (fun i => List.getElem_ofFn _) (isTotalComplex_stage h hL hf hχ)
  have hcount : Fintype.card (NoneMark (stageTokens s []) (stageLayers s D.1)) + s =
      C.m + ((stageLayers s D.1).map TokenLayer.straightNones).sum := by
    rw [show C.m = _ from List.length_ofFn.symm.trans C.split_perm.length_eq]
    have e := card_noneMark_add_length h hL hnone
    rwa [show (stageTokens s ([] : List (Strand n))).length = s by simp [stageTokens]] at e
  let a := fun p => forwardColour h (C.start p)
  obtain ⟨-, hZ⟩ := nonempty_piEquiv_zeroBlocks a (fun p => n - a p)
    (fun p => Nat.add_sub_cancel' (markStrand (C.start p).1.1).colour_lt.le)
    (fun p => -((a p * (n - a p) : ℕ) : ℤ)) hcount (List.ofFn F) (C.normalFactors k χ) hF
    ((sameTotal_stageCut h hL hf hnone hnone hχ).trans
      (sameTotal_stageNormal C hfwd χ hχ _))
  -- the normal form against the diagram, both from the diagram of the stage
  have hT := isTotalComplex_factors (stageDiagram s D hfs) χ hχ
  have hN := (sameTotal_diagramNormal C hnone hfwd (stageDiagram s D hfs) rfl χ hχ hT).2
  have hD := (sameTotal_stageDiagram hχ s D hfs hT).2
  have e := fun ε j => ((hN ε i j).some.symm.trans (hD ε i j).some)
  refine (hZ i j).map fun E => ?_
  refine ((LinearEquiv.piCongrRight fun w : Finset (Fin W.numRows) =>
    LinearEquiv.piCongrRight fun ε => (hH ε i (j - W.genDegree n w)).some).trans E).trans
    (LinearEquiv.piCongrRight fun w => LinearEquiv.piCongrRight fun q => ?_)
  refine (LinearEquiv.cast (R := k) (M := fun t =>
      totalHomology (listFamily (C.normalFactors k χ)) MarkedWeb.varDegree 0 i t ×
        totalHomology (listFamily (C.normalFactors k χ)) MarkedWeb.varDegree 1 i t) ?_).trans
    ((e 0 _).prodCongr (e 1 _))
  simp [W, S]

end FoamCat

end
