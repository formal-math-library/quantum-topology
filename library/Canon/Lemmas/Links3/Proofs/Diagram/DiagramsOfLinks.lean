import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Knot.CrossingNumber
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Published3.Diagram.UnorientedLinkDiagram

/-!
# Diagrams of links

Some proofs describe the diagrams of a link, which has period one there, by codes that need not be
planar. Officially a diagram is a planar code `Diagram.PD`, read off a plane diagram of a link of
period `2π`. Every planar code is read as an official one by `Diagram.PD.ofUnoriented`, and every
link of period one is `L.toPeriodOne` for a link `L` of period `2π`, by
`Knot.Link.toPeriodOne_ofPeriodOne`.

## Main results

* `Published3.Links.DiagramsOfLinks.represents_iff`: the diagrams of an oriented link agree.
* `Published3.Links.DiagramsOfLinks.unoriented_represents_iff`: those of an unoriented link agree.
* `Published3.Links.DiagramsOfLinks.hasCrossingNumberLE_iff`: the crossing numbers agree.
-/

open Diagram.PD
open scoped Manifold

namespace Published3.Links.DiagramsOfLinks

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- **Diagrams of oriented links.** An oriented code represents a link, run with period one, exactly
when it is planar and the official code read from it, with the same orientation, is a diagram of the
link. -/
theorem represents_iff (D : Canon.LinkDiagram) :
    D.Represents L.toPeriodOne ↔ ∃ h : D.IsPlanar,
      (ofUnoriented D.toUnorientedDiagram h).IsDiagramOf (ofLinkOrientation D h) L := by
  have key (h : D.IsPlanar) : D.Represents L.toPeriodOne ↔
      (ofUnoriented D.toUnorientedDiagram h).IsDiagramOf (ofLinkOrientation D h) L := by
    rw [isDiagramOf_iff_represents, toLinkDiagram_ofUnoriented]
  exact ⟨fun hD => ⟨hD.isPlanar, (key hD.isPlanar).1 hD⟩, fun ⟨h, hD⟩ => (key h).2 hD⟩

/-- A planar code with the over strands on the odd slots is unchanged by the passage to the official
code and back. -/
theorem toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D := by
  have hx : ∀ x : Fin D.numCrossings × Fin 4, (ofUnoriented D h).slotMap x = x := fun x =>
    Prod.ext rfl (add_zero (x.2 : ZMod 4))
  have he : (ofUnoriented D h).toUnoriented.edge = D.edge := Equiv.ext fun x =>
    (hx _).symm.trans ((slotMap_edge_toUnoriented _ x).trans (congrArg D.edge (hx x)))
  obtain ⟨m, k, e, he₁, he₂⟩ := D
  have key : ∀ (e' : Equiv.Perm (Fin m × Fin 4)) (h₁ : ∀ x, e' (e' x) = x) (h₂ : ∀ x, e' x ≠ x),
      e' = e → (⟨m, k, e', h₁, h₂⟩ : Canon.UnorientedDiagram) = ⟨m, k, e, he₁, he₂⟩ := by
    rintro _ _ _ rfl
    rfl
  exact key _ _ _ he

/-- **Diagrams of unoriented links.** A code represents a link, run with period one, as an
unoriented link exactly when it is planar and the official code read from it is the code, for some
choice of directions, of an official plane diagram of the unoriented link. -/
theorem unoriented_represents_iff (D : Canon.UnorientedDiagram) :
    D.Represents L.toPeriodOne ↔ ∃ (h : D.IsPlanar) (o : (ofUnoriented D h).Orientation)
      (E : Diagram.PlaneDiagram n), (ofUnoriented D h).Presents o E ∧
        IsUnorientedDiagramOf E L := by
  have key (h : D.IsPlanar) (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n) : D.Represents L'.toPeriodOne ↔
        ∃ o : (ofUnoriented D h).Orientation, (ofUnoriented D h).IsDiagramOf o L' := by
    rw [exists_isDiagramOf_iff_represents, toUnoriented_ofUnoriented]
  constructor
  · intro hD
    obtain ⟨o, E, hE, L', hL, hL'⟩ := (key hD.isPlanar L).1 hD
    exact ⟨hD.isPlanar, o, E, hE, L', hL.equivalent.unorientedEquivalent, hL'⟩
  · rintro ⟨h, o, E, hE, L', hL, hL'⟩
    exact ((key h L').2 ⟨o, E, hE, L', .refl L', hL'⟩).of_isIsotopicUnoriented
      (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 hL.symm)

/-- **Crossing numbers.** A link, run with period one, has a diagram with at most `m` crossings
exactly when its official crossing number is at most `m`. -/
theorem hasCrossingNumberLE_iff (m : ℕ) :
    L.toPeriodOne.HasCrossingNumberLE m ↔ Knot.crossingNumber L ≤ m := by
  constructor
  · rintro ⟨D, hD, hm⟩
    obtain ⟨h, hD⟩ := (represents_iff L D).1 hD
    exact ((isLeast_numCrossings_crossingNumber L).2 ⟨_, _, hD, rfl⟩).trans hm
  · intro hm
    obtain ⟨P, o, hP, hc⟩ := exists_isDiagramOf_numCrossings_eq L
    exact ⟨_, isDiagramOf_iff_represents.1 hP, hc.trans_le hm⟩

end Published3.Links.DiagramsOfLinks
