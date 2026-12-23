/-
The canonical classes of Lee homology on the oriented state, across births, deaths and saddles.
-/
import Canon.Lemmas.Lee.BirthStep
import Canon.Lemmas.Lee.Corner
import Canon.Lemmas.Lee.Positive
import Canon.Lemmas.Lee.SaddleStep

/-!
# Alternating enhanced states on the oriented state

The canonical classes of the Lee homology of a planar diagram are indexed by the alternating
enhanced states.  For an oriented diagram, the alternating enhanced states whose state is the
oriented state (`Diagram.PD.orientedState`) give the canonical classes of the orientation and of
the orientations that differ from it on connected pieces of the diagram.  This file shows that
such enhanced states exist and that the maps of births, deaths and saddles have a nonzero entry
at two of them:

* `KhovanovB.exists_isAlternating_orientedState`: a planar oriented diagram has an alternating
  enhanced state on its oriented state;
* `KhovanovB.exists_oriented_colourRel_saddleCorr`: for orientations of the two smoothings of a
  crossing that agree on the darts, some alternating enhanced states on the two oriented states
  give the same colour to corresponding arcs;
* `KhovanovB.exists_oriented_colourRel_addLoopEdge`: the same for a diagram and the diagram with
  one more circle.
-/

namespace Diagram.PD

/-- Orientations of the two smoothings of a crossing that agree on the darts have the same
oriented state. -/
theorem orientedState_resolve_eq {D : PD} {c : D.Crossing}
    (o₀ : (D.resolve c false).Orientation) (o₁ : (D.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) :
    (D.resolve c true).orientedState o₁ = (D.resolve c false).orientedState o₀ := by
  funext k
  exact ((D.resolve c true).orientedState_apply o₁ k).trans
    ((congrArg (fun f => ((f (k, 0) == f (k, 1)) == (D.resolve c false).oddOver k)) ho).trans
      ((D.resolve c false).orientedState_apply o₀ k).symm)

/-- Orientations of a diagram and of the diagram with one more circle that agree on the darts
have the same oriented state. -/
theorem orientedState_addLoop_eq {D : PD} (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) : D.addLoop.orientedState o' = D.orientedState o := by
  funext k
  exact (D.addLoop.orientedState_apply o' k).trans
    ((congrArg (fun f => ((f (k, 0) == f (k, 1)) == D.oddOver k)) ho).trans
      (D.orientedState_apply o k).symm)

end Diagram.PD

namespace KhovanovB

open Diagram Diagram.PD

variable {D : PD}

/-- **The oriented state carries an alternating enhanced state.**  A planar oriented diagram has
an alternating enhanced state whose state is the oriented state
(`Diagram.PD.IsPlanar.exists_isAlternating_state_eq`), here as an index of a canonical class. -/
theorem exists_isAlternating_orientedState (h : D.IsPlanar) (o : D.Orientation) :
    ∃ x : {x : EnhancedState D // x.IsAlternating}, x.1.state = D.orientedState o := by
  obtain ⟨x, hx, hxs⟩ := h.exists_isAlternating_state_eq o
  exact ⟨⟨x, hx⟩, hxs⟩

namespace EnhancedState

/-- The enhanced state `x` agrees with the orientation `o` at the dart `d`: the arcs at `d` and
at the next dart around the crossing have the same colour exactly when one of the two strands
arrives at the crossing there and the other leaves it. -/
def AgreesAt (x : EnhancedState D) (o : D.Orientation) (d : D.Dart) : Prop :=
  x.colour (D.edgeOf (D.rot d)) = x.colour (D.edgeOf d) ↔ o.out (D.rot d) ≠ o.out d

/-- An alternating enhanced state agrees with an orientation at a dart exactly when it does at
the next dart around the crossing. -/
theorem IsAlternating.agreesAt_rot_iff {x : EnhancedState D} (hx : x.IsAlternating)
    (o : D.Orientation) (d : D.Dart) : x.AgreesAt o (D.rot d) ↔ x.AgreesAt o d := by
  have hr : D.rot (D.rot d) = D.opp d := Prod.ext rfl (add_assoc _ _ _)
  unfold AgreesAt
  rw [hr, hx.colour_opp, o.out_opp]
  cases x.colour (D.edgeOf d) <;> cases x.colour (D.edgeOf (D.rot d)) <;> cases o.out d <;>
    cases o.out (D.rot d) <;> decide

/-- An alternating enhanced state agrees with an orientation at a dart exactly when it does at
the dart `0` of the same crossing. -/
theorem IsAlternating.agreesAt_iff_zero {x : EnhancedState D} (hx : x.IsAlternating)
    (o : D.Orientation) (d : D.Dart) : x.AgreesAt o d ↔ x.AgreesAt o (d.1, 0) := by
  have key : ∀ n : ℕ, x.AgreesAt o (d.1, (n : ZMod 4)) ↔ x.AgreesAt o (d.1, 0) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hx.agreesAt_rot_iff o (d.1, (n : ZMod 4))).trans ih
  have hd : d = (d.1, ((d.2.val : ℕ) : ZMod 4)) := by
    rw [ZMod.natCast_zmod_val]
  rw [hd]
  exact key d.2.val

/-- The state of an alternating enhanced state is the oriented state at a crossing exactly when
the enhanced state agrees with the orientation at the dart `0` of the crossing. -/
theorem IsAlternating.state_eq_orientedState_iff {x : EnhancedState D} (hx : x.IsAlternating)
    (o : D.Orientation) (k : D.Crossing) :
    x.state k = D.orientedState o k ↔ x.AgreesAt o (k, 0) := by
  have hr : D.rot (k, 0) = (k, 1) := Prod.ext rfl (zero_add _)
  have hover : D.oddOver k = !D.isOver (k, 0) := D.isOver_rot k 0
  unfold AgreesAt
  rw [hx.state_apply k, D.orientedState_apply o k, hover, hr]
  cases o.out (k, 0) <;> cases o.out (k, 1) <;> cases D.isOver (k, 0) <;>
    by_cases hc : x.colour (D.edgeOf (k, 1)) = x.colour (D.edgeOf (k, 0)) <;> simp [hc]

/-- An alternating enhanced state on the oriented state agrees with the orientation at every
dart. -/
theorem IsAlternating.agreesAt_of_state_eq {x : EnhancedState D} (hx : x.IsAlternating)
    {o : D.Orientation} (h : x.state = D.orientedState o) (d : D.Dart) : x.AgreesAt o d :=
  (hx.agreesAt_iff_zero o d).2 ((hx.state_eq_orientedState_iff o d.1).1 (congrFun h d.1))

/-- An alternating enhanced state that agrees with an orientation at some dart of every crossing
has the oriented state as its state. -/
theorem IsAlternating.state_eq_orientedState_of_agreesAt {x : EnhancedState D}
    (hx : x.IsAlternating) {o : D.Orientation}
    (h : ∀ k : D.Crossing, ∃ d : D.Dart, d.1 = k ∧ x.AgreesAt o d) :
    x.state = D.orientedState o := by
  funext k
  obtain ⟨d, rfl, hd⟩ := h k
  exact (hx.state_eq_orientedState_iff o d.1).2 ((hx.agreesAt_iff_zero o d).1 hd)

/-- **Transfer of the oriented state along colours.**  Let `x` and `y` be alternating enhanced
states of two oriented diagrams, `y` on the oriented state.  Suppose that every crossing of the
first diagram has a dart `d` and the second diagram a dart `d'` such that the directions at `d`
and at the next dart are those at `d'` and at the next dart, and the colours that `x` gives the
two arcs there are those that `y` gives the two arcs at `d'`, or both are the opposite colours.
Then `x` is on the oriented state. -/
theorem IsAlternating.state_eq_orientedState_of_colour {D' : PD} {x : EnhancedState D}
    {y : EnhancedState D'} (hx : x.IsAlternating) (hy : y.IsAlternating) {o : D.Orientation}
    {o' : D'.Orientation} (hyo : y.state = D'.orientedState o')
    (h : ∀ k : D.Crossing, ∃ (d : D.Dart) (d' : D'.Dart) (b : Bool), d.1 = k ∧
      y.colour (D'.edgeOf d') = (b != x.colour (D.edgeOf d)) ∧
      y.colour (D'.edgeOf (D'.rot d')) = (b != x.colour (D.edgeOf (D.rot d))) ∧
      o'.out d' = o.out d ∧ o'.out (D'.rot d') = o.out (D.rot d)) :
    x.state = D.orientedState o := by
  refine hx.state_eq_orientedState_of_agreesAt fun k => ?_
  obtain ⟨d, d', b, hk, h1, h2, h3, h4⟩ := h k
  refine ⟨d, hk, ?_⟩
  have key := hy.agreesAt_of_state_eq hyo d'
  unfold AgreesAt at key ⊢
  rw [h1, h2, h3, h4] at key
  revert key
  cases b <;> cases x.colour (D.edgeOf d) <;> cases x.colour (D.edgeOf (D.rot d)) <;>
    cases o.out d <;> cases o.out (D.rot d) <;> decide

/-- Two alternating enhanced states that give the same colours to the arcs at the darts have
the same state. -/
theorem IsAlternating.state_eq_of_colour_eq {x x' : EnhancedState D} (hx : x.IsAlternating)
    (hx' : x'.IsAlternating) (h : ∀ d, x'.colour (D.edgeOf d) = x.colour (D.edgeOf d)) :
    x'.state = x.state := by
  funext k
  rw [hx'.state_apply k, hx.state_apply k, h, h]

end EnhancedState

/-- **An oriented pair across a saddle.**  Let `c` be a crossing of a diagram whose cube of
resolutions merges or splits along every edge, and let the two smoothings of `c` be planar and
carry orientations that agree on the darts.  Then some alternating enhanced states on the
oriented states of the two smoothings give the same colour to corresponding arcs. -/
theorem exists_oriented_colourRel_saddleCorr {c : D.Crossing} (hD : IsMergeSplit D)
    (h₀ : (D.resolve c false).IsPlanar) (h₁ : (D.resolve c true).IsPlanar)
    (o₀ : (D.resolve c false).Orientation) (o₁ : (D.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) :
    ∃ (x : {x : EnhancedState (D.resolve c false) // x.IsAlternating})
      (y : {y : EnhancedState (D.resolve c true) // y.IsAlternating}),
      x.1.state = (D.resolve c false).orientedState o₀ ∧
        y.1.state = (D.resolve c true).orientedState o₁ ∧ ColourRel (D.saddleCorr c) x y := by
  have hst := orientedState_resolve_eq o₀ o₁ ho
  obtain ⟨x, hx⟩ := exists_isAlternating_orientedState h₀ o₀
  obtain ⟨y, hy⟩ := exists_isAlternating_orientedState h₁ o₁
  have hMS := hD x.1.lift.state c x.1.lift_state_self
  have hyl : y.1.lift.state = Function.update x.1.lift.state c true :=
    (lift_state_eq_update_iff x.1 y.1).2 (hy.trans (hst.trans hx.symm))
  rw [← hyl] at hMS
  rcases hMS with hM | hS
  · -- the two arcs at `c` lie on one circle of the oriented state of the `1`-smoothing
    obtain ⟨x', hs', hl⟩ := exists_saddle_source hD y.1 (congrArg y.1.lift.label hM.2.1)
    exact ⟨⟨x', isAlternating_of_lift_label_eq hl y.2⟩, y, hs'.symm.trans (hy.trans hst), hy,
      (colourRel_saddleCorr_iff _ y).2 fun z => (hl z).symm⟩
  · -- the two arcs at `c` lie on one circle of the oriented state of the `0`-smoothing
    obtain ⟨y', hs', hl⟩ := exists_saddle_target hD x.1 (congrArg x.1.lift.label hS.2.1)
    exact ⟨x, ⟨y', isAlternating_of_lift_label_eq hl x.2⟩, hx, hs'.trans (hx.trans hst.symm),
      (colourRel_saddleCorr_iff x _).2 hl⟩

/-- **An oriented pair across a birth.**  For orientations of a planar diagram and of the
diagram with one more circle that agree on the darts, some alternating enhanced states on the
two oriented states give the same colours to the arcs of the diagram. -/
theorem exists_oriented_colourRel_addLoopEdge (h : D.IsPlanar) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (ho : o'.out = o.out) :
    ∃ (x : {x : EnhancedState D // x.IsAlternating})
      (Y : {Y : EnhancedState D.addLoop // Y.IsAlternating}),
      x.1.state = D.orientedState o ∧ Y.1.state = D.addLoop.orientedState o' ∧
        ColourRel (fun e e' => e' = D.addLoopEdge e) x Y := by
  obtain ⟨x, hx⟩ := exists_isAlternating_orientedState h o
  exact ⟨x, ⟨x.1.addLoop false, (EnhancedState.isAlternating_addLoop_iff x.1 false).2 x.2⟩, hx,
    hx.trans (orientedState_addLoop_eq o o' ho).symm,
    (colourRel_addLoopEdge_iff _ _).2 (EnhancedState.removeLoop_addLoop x.1 false)⟩

end KhovanovB
