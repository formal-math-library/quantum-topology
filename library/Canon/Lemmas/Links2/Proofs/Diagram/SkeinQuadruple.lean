import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Diagram.Skein
import Canon.Lemmas.Links2.Proofs.Diagram.Smoothing
import Canon.Other.Proofs.KnotPolynomial.Skein
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.SmoothingIso

/-!
# Skein quadruples of links and Kauffman quadruples of diagrams

`Canon.Link.IsSkeinQuadruple` asks of four links without orientation that one diagram gives them at
one of its crossings: as it stands, with the crossing switched, and with its two smoothings. This is
the official relation `Diagram.PD.IsKauffmanQuadruple` between four diagrams of the links.

## Main result

* `Published2.Links.SkeinQuadruple.isSkeinQuadruple_toPeriodOne_iff`: four links form a skein
  quadruple exactly when they have diagrams that form a Kauffman quadruple.
-/

open Diagram
open scoped Manifold

namespace Published2.Links.SkeinQuadruple

/-- A planar code read as a code with labels, and back, is the code up to a renumbering. -/
theorem isIso_toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (PD.ofUnoriented D h).toUnoriented.IsIso D := by
  have hs : ∀ x : Fin D.numCrossings × Fin 4, (PD.ofUnoriented D h).slotMap x = x := fun x =>
    Prod.ext rfl (add_zero x.2)
  have key : ∀ x : Fin D.numCrossings × Fin 4,
      (PD.ofUnoriented D h).toUnoriented.edge x = D.edge x := fun x =>
    (hs _).symm.trans (((PD.ofUnoriented D h).slotMap_edge_toUnoriented x).trans
      (congrArg D.edge (hs x)))
  refine ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  have h0 : ∀ y : Fin D.numCrossings × Fin 4, (y.1, y.2 + if false then 2 else 0) = y := fun y =>
    Prod.ext rfl (add_zero y.2)
  exact (h0 _).trans ((key x).trans (congrArg D.edge (h0 x).symm))

variable {n₁ n₂ m₁ m₂ : ℕ} {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
  {LA : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₁}
  {LB : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₂}

/-- Four links form a skein quadruple exactly when they have diagrams, for some directions of their
components, that form a Kauffman quadruple: the same outside one crossing, at which the second has
the crossing changed, the third the `A`-smoothing and the fourth the `B`-smoothing. -/
theorem isSkeinQuadruple_toPeriodOne_iff :
    Canon.Link.IsSkeinQuadruple L₁.toPeriodOne L₂.toPeriodOne LA.toPeriodOne LB.toPeriodOne ↔
      ∃ Dp Dm D₀ Di : PD, PD.IsKauffmanQuadruple Dp Dm D₀ Di ∧ (∃ o, Dp.IsDiagramOf o L₁) ∧
        (∃ o, Dm.IsDiagramOf o L₂) ∧ (∃ o, D₀.IsDiagramOf o LA) ∧ ∃ o, Di.IsDiagramOf o LB := by
  simp only [PD.exists_isDiagramOf_iff_represents]
  constructor
  · rintro ⟨D, c, h₁, h₂, hA, hB⟩
    set P := PD.ofUnoriented D h₁.isPlanar
    have hP : P.toUnoriented.IsIso D := isIso_toUnoriented_ofUnoriented D h₁.isPlanar
    obtain ⟨c', hs, hc⟩ := hP.symm.exists_crossing c
    exact ⟨P, P.crossingChange c', P.resolve c' false, P.resolve c' true, ⟨c', rfl, rfl, rfl⟩,
      h₁.of_isIso hP.symm, h₂.of_isIso (hc.trans (Smoothing.isIso_switchCrossing P c')),
      hA.of_isIso ((hs false).trans (Smoothing.isIso_smooth P c' false)),
      hB.of_isIso ((hs true).trans (Smoothing.isIso_smooth P c' true))⟩
  · rintro ⟨P, -, -, -, ⟨c, rfl, rfl, rfl⟩, h₁, h₂, hA, hB⟩
    exact ⟨P.toUnoriented, c, h₁, h₂.of_isIso (Smoothing.isIso_switchCrossing P c).symm,
      hA.of_isIso (Smoothing.isIso_smooth P c false).symm,
      hB.of_isIso (Smoothing.isIso_smooth P c true).symm⟩

end Published2.Links.SkeinQuadruple
