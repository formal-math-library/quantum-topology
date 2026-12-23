/-
Ambient isotopic curves without crossings have the same class in the skein algebra of diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.SameInner
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.SameWall

/-!
# Ambient isotopic curves

Two smooth curves without crossings on a marked surface whose points are ambient isotopic have the
same class in the skein algebra of smooth diagrams.

## Main results

* `Published2.Links.ArcIsotopy.mk_eq_of_ambientIsotopic`: simple arcs.
* `Published2.Links.ArcIsotopy.mk_single_eq_of_ambientIsotopic`: the curves of diagrams.
-/

noncomputable section

open Set
open scoped Manifold

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open _root_.MarkedSurface (AmbientIsotopic)

variable {S : Canon.MarkedSurface}

/-- **Ambient isotopic simple arcs have the same class.** -/
theorem mk_eq_of_ambientIsotopic {A B : SimpleArc S}
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram := by
  by_cases h01 : A.curve 1 = A.curve 0
  · rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (A.curve 0) with hi | hb
    exacts [mk_eq_of_inner hi h01 h, mk_eq_of_wall hb h01 h]
  · exact mk_eq_of_ne (Ne.symm h01) h

/-- **Ambient isotopic curves without crossings have the same class.** -/
theorem mk_single_eq_of_ambientIsotopic {D D' : CurveDiagram S} {i : Fin D.numCurves}
    {j : Fin D'.numCurves} (hD : (D.single i).IsCrossingless) (hD' : (D'.single j).IsCrossingless)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (D.component i) (D'.component j)) :
    ClassicalSkeinAlgebra.mk (D.single i) = ClassicalSkeinAlgebra.mk (D'.single j) := by
  have hij : D'.isArc j = false ↔ D.isArc i = false := by
    obtain ⟨k, -, -, hM, hk⟩ := h
    rw [← CurveDiagram.component_inter_marked_eq_empty_iff,
      ← CurveDiagram.component_inter_marked_eq_empty_iff, ← hk,
      ← image_eq_empty (f := k 1) (s := D.component i ∩ _), image_inter (k 1).injective,
      image_congr (hM 1), image_id']
  cases hi : D.isArc i
  · exact CurveDiagram.mk_single_eq_of_ambientIsotopic hD hD' hi (hij.2 hi) h
  · have hj : D'.isArc j = true := by
      rw [← Bool.not_eq_false, hij, hi]
      simp
    rw [← SimpleArc.mk_diagram_ofSingle D i hi hD, ← SimpleArc.mk_diagram_ofSingle D' j hj hD']
    rw [CurveDiagram.component_eq_image_Icc, CurveDiagram.component_eq_image_Icc] at h
    exact mk_eq_of_ambientIsotopic h

end Published2.Links.ArcIsotopy

end
