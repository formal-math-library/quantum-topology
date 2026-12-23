import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Knot.NumComponents
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Links2.Proofs.Diagram.Erasure

/-!
# Smoothings, alternation, adequacy and components of a code

Smoothings, alternating and `A`-adequate diagrams and the number of components are defined for the
codes `Canon.UnorientedDiagram` of the proofs and for the official codes `Diagram.PD`. They agree
on a planar code of the first kind and the code of the second kind read from it; and the number of
components is that of the links in space which the code draws.

## Main results

* `Published2.Links.Diagram.smooth_eq_smoothPartner`: the smoothing arcs are the same.
* `Published2.Links.Diagram.isAlternating_iff`, `isAAdequate_iff`: so are the alternating and the
  `A`-adequate diagrams.
* `Published2.Links.Diagram.link_numComponents_eq`, `exists_link_numComponents_eq`: the number of
  components of a code is the number of components of the link that it draws.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open scoped Manifold

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- **Smoothings.** The arcs by which `Canon.UnorientedDiagram.smoothPartner` replaces the
crossings of a planar code are those of `Diagram.PD.smooth`, where the set `B` of the crossings
with the `B`-smoothing is read as a state. -/
theorem smooth_eq_smoothPartner (B : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    (ofUnoriented D h).smooth (fun c : Fin D.numCrossings => decide (c ∈ B)) x =
      D.smoothPartner B x :=
  (smooth_ofUnoriented D h _ x).trans (congrArg (D.smoothPartner · x) (trueSet_decide_mem B))

/-- **Alternating diagrams.** A planar code is alternating in the sense of
`Canon.UnorientedDiagram.IsAlternating` exactly when the code read from it is so in the sense of
`Diagram.PD.IsAlternating`. -/
theorem isAlternating_iff : (ofUnoriented D h).IsAlternating ↔ D.IsAlternating := by
  refine forall_congr' fun x => ?_
  rw [isOver_ofUnoriented, isOver_ofUnoriented]
  have key : ∀ s t : Fin 4, decide (t = 1 ∨ t = 3) = !decide (s = 1 ∨ s = 3) ↔
    (s : ℕ) % 2 ≠ (t : ℕ) % 2 := by decide
  exact key x.2 (D.edge x).2

/-- **Adequate diagrams.** A planar code is `A`-adequate in the sense of
`Canon.UnorientedDiagram.IsAAdequate` exactly when the code read from it is so in the sense of
`Diagram.PD.IsAAdequate`. -/
theorem isAAdequate_iff : (ofUnoriented D h).IsAAdequate ↔ D.IsAAdequate :=
  isAAdequate_ofUnoriented_iff D h

variable {D h}

/-- **Components.** If a planar code is a diagram of a link in space, then
`Canon.UnorientedDiagram.numComponents` counts the components of this link. -/
theorem link_numComponents_eq {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {o : (ofUnoriented D h).Orientation} (hL : (ofUnoriented D h).IsDiagramOf o L) :
    L.numComponents = D.numComponents := by
  rw [← numComponentsB_ofUnoriented D h, hL.numComponents_eq]
  exact L.card_connectedComponents_carrier

variable (D h)

/-- Every planar code is a diagram of a link in space, which has as many components as
`Canon.UnorientedDiagram.numComponents` says. -/
theorem exists_link_numComponents_eq :
    ∃ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (o : (ofUnoriented D h).Orientation),
      (ofUnoriented D h).IsDiagramOf o L ∧ L.numComponents = D.numComponents := by
  obtain ⟨k, m, v, hv⟩ := (ofUnoriented D h).isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, L, hL, -⟩ := hv.exists_isDiagramOf one_pos one_pos
  exact ⟨k, L, o, hL, link_numComponents_eq hL⟩

end Published2.Links.Diagram
