/-
Lemmas only: the triple of two pairs of systems on the surface of a stage.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageAnalytic

/-!
# Triples on stages

Two pairs of systems on the surface of a stage with one first system make a triple, if the second
systems cross and no point lies on three circles.  So do two pairs with one second system, which
comes first in the triple.

## Main definitions

* `FurtherProofs.ContactClass.stageTriple`: the triple of pairs with one first system.
* `FurtherProofs.ContactClass.lowerStageTriple`: the triple of pairs with one second system.
-/

open Set Canon HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.MOV
open FloerAnalysis.Isotopy (IsDiagramFamily)
open Manifold3 (circleSet)

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {a a' b c : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- Systems off the basepoint are families for the diagram of the stage. -/
theorem isDiagramFamily_of_isSystem (h : IsSystem (range A.diagram.w) c) :
    IsDiagramFamily A.diagram c where
  isSmoothEmbedding := h.isSmoothEmbedding
  disjoint := h.disjoint
  w_notMem k hk := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hk
    exact disjoint_left.1 (h.disjoint_avoid i) hi (mem_range_self k)
  component p hp := by
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    refine existsUnique_of_exists_of_unique ⟨Fin.cast A.k_eq_one.symm 0,
      h.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl ?_⟩
      fun _ _ _ _ => Subsingleton.elim _ _
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi => disjoint_left.1 (h.disjoint_avoid i) hi (mem_range_self _)

/-- **The triple of two pairs** with one first system. -/
abbrev stageTriple (g : A.IsSystemPair a b) (g' : A.IsSystemPair a c) (hbc : Crosses b c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) : MultiDiagram 3 :=
  FarFloer.Signs.moveTriple (isDiagramFamily_of_isSystem g.lower)
    (isDiagramFamily_of_isSystem g.upper) (isDiagramFamily_of_isSystem g'.upper) g.crosses hbc
    g'.crosses h3

/-- **The triple of two pairs** with one second system. -/
abbrev lowerStageTriple (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b) (haa' : Crosses a a')
    (h3 : circleSet b ∩ circleSet a ∩ circleSet a' = ∅) : MultiDiagram 3 :=
  FarFloer.Signs.moveTriple (isDiagramFamily_of_isSystem g.upper)
    (isDiagramFamily_of_isSystem g.lower) (isDiagramFamily_of_isSystem g'.lower)
    (crosses_symm g.crosses) haa' (crosses_symm g'.crosses) h3

end FurtherProofs.ContactClass

end
