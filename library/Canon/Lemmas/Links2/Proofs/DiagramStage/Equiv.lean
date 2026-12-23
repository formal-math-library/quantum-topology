import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant
import Canon.Published2.HeegaardDiagram.Embedded

/-!
# Stages and embedded Heegaard diagrams

In the proofs a stage is a pointed Heegaard diagram with one basepoint whose surface is the frontier
of an open set of a closed oriented three-manifold. If the open set is a side of the manifold, the
stage is an official embedded diagram, with the closure of the side and its complement as the two
handlebodies, and all embedded diagrams with one basepoint arise like this. No other stage is an
embedded diagram in this way.

## Main definitions

* `Published2.Links.DiagramStage.ofStage`: the embedded diagram of a stage.
* `Published2.Links.DiagramStage.equiv`: stages at sides are embedded diagrams with one basepoint.

## Main results

* `Published2.Links.DiagramStage.isSide_iff`: the stages that are embedded diagrams.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DiagramStage

open HeegaardDiagram

variable {M : Canon.ClosedOrientedManifold 3}

/-- The embedded diagram of a stage at a side: the closure of the side is the handlebody of the
lower circles and its complement that of the upper circles. -/
def ofStage (A : MOV.Stage M) (hA : MOV.IsSide A.side) :
    EmbeddedDiagram (Manifold.Orientation.ofOther M.orientation) where
  toPointedDiagram := A.diagram
  lowerBody := closure A.side
  upperBody := A.sideᶜ
  inclusion := A.map
  isDiagram := A.isComplexHeegaardDiagram hA

/-- A side is the interior of its closure. -/
theorem interior_closure_side {A : MOV.Stage M} (hA : MOV.IsSide A.side) :
    interior (closure A.side) = A.side := by
  rw [MOV.interior_fst_eq (A.isComplexHeegaardDiagram hA).isPointed.isHeegaardSplitting,
    compl_compl]

/-- The open set of a stage is a side of the manifold exactly when the surface, the closure of the
open set and its complement are those of a Heegaard diagram of the manifold. -/
theorem isSide_iff {A : MOV.Stage M} : MOV.IsSide A.side ↔
    HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      A.diagram.genus A.diagram.k (closure A.side) A.sideᶜ
      (fun i => A.map ∘ A.diagram.lower (Fin.cast A.diagram.genus_add_k_sub_one i))
      (fun i => A.map ∘ A.diagram.upper (Fin.cast A.diagram.genus_add_k_sub_one i))
      (A.map ∘ A.diagram.w) A.map := by
  refine ⟨A.isComplexHeegaardDiagram, fun h => ?_⟩
  have hs := h.isPointed.isHeegaardSplitting
  have := hs.connectedSpace
  have hside : (MOV.Stage.ofDiagram A.k_eq_one h).side = A.side :=
    (MOV.interior_fst_eq hs).trans (compl_compl _)
  exact hside ▸ MOV.Stage.isSide_ofDiagram A.k_eq_one h

/-- **Stages at sides are embedded Heegaard diagrams** with one basepoint. -/
def equiv : {A : MOV.Stage M // MOV.IsSide A.side} ≃
    {D : EmbeddedDiagram (Manifold.Orientation.ofOther M.orientation) // D.k = 1} where
  toFun A := ⟨ofStage A.1 A.2, A.1.k_eq_one⟩
  invFun D := ⟨.ofDiagram D.2 D.1.isDiagram,
    have := D.1.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
    MOV.Stage.isSide_ofDiagram D.2 D.1.isDiagram⟩
  left_inv A := by
    have h := interior_closure_side A.2
    obtain ⟨⟨D, hk, U, hU, e, hpl⟩, hA⟩ := A
    refine Subtype.ext ?_
    dsimp only [MOV.Stage.ofDiagram, ofStage]
    congr 1
  right_inv D := by
    obtain ⟨⟨D, H₁, H₂, ι, hD⟩, hk⟩ := D
    have hs := hD.isPointed.isHeegaardSplitting
    refine Subtype.ext ?_
    simp only [MOV.Stage.ofDiagram, ofStage, EmbeddedDiagram.mk.injEq, heq_eq_eq, true_and,
      and_true]
    exact ⟨(MOV.closure_interior_fst hs).1, compl_eq_comm.1 (MOV.interior_fst_eq hs).symm⟩

end Published2.Links.DiagramStage
