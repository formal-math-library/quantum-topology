/-
An oriented link diagram is drawn in the plane without a graph.
-/
import Canon.Diagram.Component
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.FurtherTheory.GraphDiagram.Planar

/-!
# The arcs of a link diagram

A link diagram is a regular planar projection of a link together with the empty graph.  Here are the
two facts that this needs: its arcs are drawn in the plane, and they join two darts, together with
the straight passages across the crossings, exactly when the darts lie on one component of the link.

## Main results

* `FurtherTheory.GraphPD.isPlanar_ofLink`: the arcs are drawn in the plane.
* `FurtherTheory.GraphPD.eqvGen_ofLink_iff`: the edges are the components of the link.
-/

open Equiv CombinatorialMapB

namespace FurtherTheory.GraphPD

/-- The arcs of a link diagram are drawn in the plane. -/
theorem isPlanar_ofLink (D : Diagram.PD) :
    IsPlanar (sumCongr (Diagram.quarterTurn D.numCrossings) (1 : Perm (Fin 0)))
      (sumCongr D.edgePerm (1 : Perm (Fin 0))) := by
  have h : IsPlanar D.rotPerm D.edgePerm :=
    (isPlanar_iff_euler _ _).2 D.isPlanar.numOrbits_add
  have h₁ : (sumEmpty D.Dart (Fin 0)).symm.permCongr D.rotPerm =
      sumCongr (Diagram.quarterTurn D.numCrossings) 1 := by
    ext (d | i)
    · rfl
    · exact i.elim0
  have h₂ : (sumEmpty D.Dart (Fin 0)).symm.permCongr D.edgePerm = sumCongr D.edgePerm 1 := by
    ext (d | i)
    · rfl
    · exact i.elim0
  rw [← h₁, ← h₂]
  exact (isPlanar_permCongr_iff _).2 h

/-- The arcs of a link diagram and the straight passages across its crossings join two darts exactly
when the darts lie on one component of the link. -/
theorem eqvGen_ofLink_iff (D : Diagram.PD) (d e : D.Dart) :
    Relation.EqvGen (fun x y : Dart D.numCrossings 0 =>
      y = sumCongr D.edgePerm 1 x ∨ y = across x) (Sum.inl d) (Sum.inl e) ↔
      D.componentSetoid d e := by
  constructor
  · intro h
    suffices h' : ∀ x y : Dart D.numCrossings 0, Relation.EqvGen (fun x y =>
        y = sumCongr D.edgePerm 1 x ∨ y = across x) x y →
        D.componentSetoid (sumEmpty _ _ x) (sumEmpty _ _ y) from h' _ _ h
    intro x y h
    induction h with
    | rel x y h =>
      rcases x with x | i
      · rcases h with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · exact i.elim0
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end FurtherTheory.GraphPD
