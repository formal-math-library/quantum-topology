/-
Two stages of a manifold with one basepoint lead by moves which keep it to a common stage.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Stages.CommonStageAtPoint

/-!
# A common stage of two stages at sides

A stage is at a side when its surface splits the manifold into two handlebodies.  Then it is the
stage of a Heegaard diagram of the manifold, so from two such stages at one point moves forwards
which keep the point lead to one stage.

## Main results

* `FurtherProofs.KuperbergFramed.isSide_of_isHeegaardSplitting`: a stage whose surface splits the
  manifold into handlebodies is at a side.
* `FurtherProofs.KuperbergFramed.exists_common_stage`: the common stage.
-/

noncomputable section

open Set

namespace FurtherProofs.KuperbergFramed

open FloerAnalysis.MOV FloerAnalysis.MOV.Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M} {g : ℕ} {w : M.carrier}

/-- A stage whose surface splits the manifold into two handlebodies is at a side. -/
theorem isSide_of_isHeegaardSplitting [ConnectedSpace M.carrier]
    (h : Manifold3.IsHeegaardSplitting g (closure A.side) A.sideᶜ) : IsSide A.side := by
  have hs := FloerAnalysis.BP.isSide_interior_fst h A.placed.contMDiff A.placed.isEmbedding
    A.placed.injective_mfderiv (A.placed.range_eq.trans A.isOpen_side.frontier_eq)
  rwa [interior_fst_eq h, compl_compl] at hs

/-- A stage at a side is the stage of its diagram. -/
theorem ofDiagram_isComplexHeegaardDiagram (A : Stage M) (hA : IsSide A.side) :
    ofDiagram A.k_eq_one (A.isComplexHeegaardDiagram hA) = A := by
  have h : interior (closure A.side) = A.side := by
    rw [interior_fst_eq (A.isComplexHeegaardDiagram hA).isPointed.isHeegaardSplitting, compl_compl]
  simp only [ofDiagram, h]

/-- **From two stages at one point moves forwards lead to one stage.**  Two stages of a connected
manifold at sides, with their basepoints at `w`, lead to a common one by isotopies of the manifold
which keep `w`, moves of one family of circles off `w`, and stabilisations off `w`. -/
theorem exists_common_stage [ConnectedSpace M.carrier] (hA : IsSide A.side) (hB : IsSide B.side)
    (hAw : A.IsAtPoint w) (hBw : B.IsAtPoint w) :
    ∃ E, Relation.ReflTransGen (IsForwardStep {w}) A E ∧
      Relation.ReflTransGen (IsForwardStep {w}) B E := by
  have hw : ∀ {X : Stage M}, X.IsAtPoint w → ∀ i, X.map (X.diagram.w i) = w := fun hX i =>
    hX.le (mem_image_of_mem _ (mem_range_self i))
  have h := exists_common_ofDiagram A.k_eq_one (A.isComplexHeegaardDiagram hA) B.k_eq_one
    (B.isComplexHeegaardDiagram hB) (hw hAw) (hw hBw)
  rwa [ofDiagram_isComplexHeegaardDiagram A hA, ofDiagram_isComplexHeegaardDiagram B hB] at h

end FurtherProofs.KuperbergFramed

end
