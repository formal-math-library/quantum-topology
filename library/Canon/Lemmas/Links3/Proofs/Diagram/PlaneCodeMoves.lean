import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.UnorientedMoveRelations
import Canon.Lemmas.Links2.Proofs.Diagram.ReidemeisterStep
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedEquivalence

/-!
# Reidemeister moves of planar codes and of plane diagrams

`Diagram.PlaneDiagram` is a link diagram drawn by immersed curves in the plane, and
`Diagram.PD.Presents` says that an official code is read off it.  Let `E` and `E'` be plane diagrams
from which the planar codes `D` and `D'` of the type `Canon.UnorientedDiagram` are read.

* `reidemeisterEquiv_iff`: the codes are joined by renumberings and Reidemeister moves exactly when
  the plane diagrams are joined by isotopies of the plane and Reidemeister moves, directions being
  disregarded.
* `planarStep_of_isOmega1`, `planarStep_of_isFOmega1`, `planarStep_of_isOmega2`,
  `planarStep_of_isOmega3`: a single move between the plane diagrams is a move of the same name
  between the codes.

The equivalence goes through the links of which the codes and the plane diagrams are diagrams: a
code is drawn on the sphere, so that a single move of codes may need isotopies across infinity and
further moves in the plane.
-/

open Diagram (PD PlaneDiagram)
open Diagram.PD (ofUnoriented)
open Canon.UnorientedDiagram
open Published2.Links.Diagram (isOmega1_iff isFOmega1_iff isOmega2_iff isOmega3_iff_planarStep)
open scoped Manifold

namespace Published3.Links.PlaneCodeMoves

variable {n : ℕ} {E E' : PlaneDiagram n}

/-- **Reidemeister's theorem for plane diagrams without directions**: two plane diagrams with the
same number of curves are joined by isotopies of the plane and Reidemeister moves exactly when their
links are equivalent as links without directions. -/
theorem unorientedReidemeisterEquivalent_iff
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : E.IsDiagramOf L) (h' : E'.IsDiagramOf L') :
    E.UnorientedReidemeisterEquivalent E' ↔ L.UnorientedEquivalent L' := by
  refine ⟨fun hE => hE.unorientedEquivalent h h', ?_⟩
  rintro ⟨σ, ε, hi⟩
  obtain ⟨M, hM, hp⟩ := (h.reindex σ).reorient ε
  obtain ⟨M', hM', hp'⟩ := h'
  have h1 : E.UnorientedReidemeisterEquivalent (E.reindex σ) :=
    .rel _ _ (Or.inl (PlaneDiagram.PlaneIsotopic.unorientedPlaneIsotopic
      ⟨σ, PlaneDiagram.NumberedIsotopic.refl _⟩))
  exact (h1.trans (PlaneDiagram.unorientedReidemeisterEquivalent_reorient _ ε)).trans
    (Diagram.orientedReidemeisterEquivalent_of_isotopic hp hp'
      ((hM.symm.trans hi).trans hM')).toReidemeisterEquivalent.unorientedReidemeisterEquivalent

variable {D D' : Canon.UnorientedDiagram} {hD : D.IsPlanar} {hD' : D'.IsPlanar}

variable {o : (ofUnoriented D hD).Orientation} {o' : (ofUnoriented D' hD').Orientation}

/-- **Reidemeister equivalence of codes and of plane diagrams without directions**: two plane
diagrams are joined by isotopies of the plane and Reidemeister moves exactly when their codes are
joined by renumberings and Reidemeister moves. -/
theorem reidemeisterEquiv_iff (h : (ofUnoriented D hD).Presents o E)
    (h' : (ofUnoriented D' hD').Presents o' E') :
    D.ReidemeisterEquiv D' ↔ E.UnorientedReidemeisterEquivalent E' := by
  obtain ⟨L, hL⟩ := E.exists_isDiagramOf
  obtain ⟨L', hL'⟩ := E'.exists_isDiagramOf
  exact (UnorientedMoves.reidemeisterEquivalent_ofUnoriented_iff hD hD').symm.trans
    ((Checks.CodeMoves.reidemeisterEquivalent_iff_unorientedEquivalent ⟨E, h, hL⟩
      ⟨E', h', hL'⟩).trans (unorientedReidemeisterEquivalent_iff hL hL').symm)

/-- A first move between plane diagrams is a first move between their codes. -/
theorem planarStep_of_isOmega1 (h : (ofUnoriented D hD).Presents o E)
    (h' : (ofUnoriented D' hD').Presents o' E') (hE : E.IsOmega1 E') :
    PlanarStep IsReidemeisterOne D D' :=
  (isOmega1_iff hD hD').1 (hE.isOmega1_of_presents h h')

/-- A framed first move between plane diagrams is one between their codes. -/
theorem planarStep_of_isFOmega1 (h : (ofUnoriented D hD).Presents o E)
    (h' : (ofUnoriented D' hD').Presents o' E') (hE : E.IsFOmega1 E') :
    PlanarStep IsFramedReidemeisterOne D D' :=
  (isFOmega1_iff hD hD').1 (hE.isFOmega1_of_presents h h')

/-- A second move between plane diagrams is a second move between their codes. -/
theorem planarStep_of_isOmega2 (h : (ofUnoriented D hD).Presents o E)
    (h' : (ofUnoriented D' hD').Presents o' E') (hE : E.IsOmega2 E') :
    PlanarStep IsReidemeisterTwo D D' :=
  (isOmega2_iff hD hD').1 (hE.isOmega2_of_presents h h')

/-- A third move between plane diagrams is a third move between their codes. -/
theorem planarStep_of_isOmega3 (h : (ofUnoriented D hD).Presents o E)
    (h' : (ofUnoriented D' hD').Presents o' E') (hE : E.IsOmega3 E') :
    PlanarStep IsReidemeisterThree D D' :=
  (isOmega3_iff_planarStep hD hD').1 (hE.isOmega3_of_presents h h')

end Published3.Links.PlaneCodeMoves
