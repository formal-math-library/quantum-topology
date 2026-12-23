/-
The Euler characteristic of the saddle from an ellipse to two ovals.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.Cobordism.SaddleStep
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleEuler

/-!
# The Euler characteristic of the saddle

The saddle from an ellipse to two ovals is the cobordism of a saddle step between frames without
crossings, so its Euler characteristic is minus one.

## Main results

* `Knot.eulerCharacteristic_saddleCobordism`.
-/

open AlgebraicTopology Diagram
open scoped Manifold ContDiff

namespace Knot

/-- The code without crossings and with `k` circles. -/
private def circles (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩

/-- The saddle from an ellipse to two ovals has Euler characteristic `-1`. -/
theorem eulerCharacteristic_saddleCobordism :
    eulerCharacteristic saddleCobordism.surface = -1 := by
  have o : ∀ n, (circles n).Orientation := fun n =>
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨comp₁, par₁, hm₁⟩ := PD.presents_of_numCrossings_eq_zero _ (o 1)
    (PlaneDiagram.ofLinkInjective saddleBottom
      (vertProj_deriv_ne_zero_of_flat _ saddleBottom_apply_two)
      (sameParam_of_vertProj_eq_of_flat _ saddleBottom_apply_two)) rfl rfl
    (PlaneDiagram.crossings_ofLinkInjective _ _ _)
  obtain ⟨comp₂, par₂, hm₂⟩ := PD.presents_of_numCrossings_eq_zero _ (o 2)
    (PlaneDiagram.ofLinkInjective saddleTop
      (vertProj_deriv_ne_zero_of_flat _ saddleTop_apply_two)
      (sameParam_of_vertProj_eq_of_flat _ saddleTop_apply_two)) rfl rfl
    (PlaneDiagram.crossings_ofLinkInjective _ _ _)
  let F : Frame ⟨circles 1, o 1⟩ :=
    ⟨1, saddleBottom, _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, comp₁, par₁, hm₁,
      (finCongr hm₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨circles 2, o 2⟩ :=
    ⟨2, saddleTop, _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, comp₂, par₂, hm₂,
      (finCongr hm₂.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let s : MovieStep ⟨circles 1, o 1⟩ ⟨circles 2, o 2⟩ :=
    ⟨MoveKind.saddle, fun d _ => d.1.elim0,
      fun j j' => Set.range (F.diagram (F.loop j)) = Set.range (G.diagram (G.loop j')),
      fun _ d' => d'.1.elim0, fun d _ => d.1.elim0⟩
  have hs : IsSaddleStep F G saddleCobordism s :=
    isSaddleStep_of_carrier_eq_saddleCarrier (F := F) (G := G) (s := s) rfl rfl
      ⟨fun d => d.1.elim0, fun _ _ => Iff.rfl, fun _ d' => d'.1.elim0, fun d => d.1.elim0⟩
  exact FurtherNotions.HaydenSundberg.eulerCharacteristic_of_isSaddleStep (F := F) (G := G) hs

end Knot
