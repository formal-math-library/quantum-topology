/-
Stackings of link diagrams: existence, the diagram with crossings erased, and the components
across a triangle flip.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# Existence of stackings, and stackings of a diagram with crossings erased

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` computes a diagram towards the target of a stacking, a
height function on its passages with one local minimum on every component and with the components
in disjoint layers.  This file shows that every diagram has a stacking: direct the components in
any way, take a marking of the directed diagram, that is, times that increase along every
component from a first passage to a last one, and give every passage the time at which the strand
arrives there.

It also shows that a stacking restricts to the diagram with some crossings erased (the strands
being pulled straight through them, as when a curl or a two-sided face is removed).  The next
passage of the smaller diagram is the first later passage of the larger diagram at a crossing
that is kept; if the heights fell from a passage to the next one in the larger diagram and did
not fall in the smaller diagram although the component has a lower passage that is kept, the
heights along the component would have two local minima.

Finally, moving a strand across a triangle exchanges passages along the strands, so that the
components, and with them the sum of the signs of the crossings of a component with itself, are
kept.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

namespace KauffmanDescent

open _root_.Diagram PD Descent Goeritz

/-- The dart at which the strand through the dart `d` arrives at the crossing of `d`. -/
def arrival {D : PD} (o : D.Orientation) (d : D.Dart) : D.Dart :=
  if o.out d = true then D.opp d else d

/-- The strand arrives at the arrival dart. -/
theorem out_arrival {D : PD} (o : D.Orientation) (d : D.Dart) : o.out (arrival o d) = false := by
  unfold arrival
  split_ifs with h
  · rw [o.out_opp, h]; rfl
  · simpa using h

/-- The arrival dart of a dart is the dart itself or the opposite one. -/
theorem arrival_eq_or {D : PD} (o : D.Orientation) (d : D.Dart) :
    arrival o d = d ∨ arrival o d = D.opp d := by
  unfold arrival
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The two darts of a passage have the same arrival dart. -/
theorem arrival_opp {D : PD} (o : D.Orientation) (d : D.Dart) :
    arrival o (D.opp d) = arrival o d := by
  unfold arrival
  rw [o.out_opp]
  cases h : o.out d
  · simp [D.opp_opp]
  · simp

/-- A dart at which a strand arrives is its own arrival dart. -/
theorem arrival_of_out_eq_false {D : PD} (o : D.Orientation) {d : D.Dart}
    (h : o.out d = false) : arrival o d = d := by
  unfold arrival
  rw [if_neg (by simp [h])]

/-- The passage after the passage through the far end of the arc at `d` is the passage through
`d`, when the strand arrives at `d`. -/
theorem nextPass_arrival_edge {D : PD} (o : D.Orientation) {d : D.Dart} (h : o.out d = false) :
    nextPass D (arrival o (D.edge d)) = d := by
  have h' : o.out (D.edge d) = true := by rw [o.out_edge, h]; rfl
  unfold arrival
  rw [if_pos h', nextPass_apply, D.opp_opp, D.edge_edge]

/-- Passing along an arc moves the arrival dart within its cycle of passages. -/
theorem sameCycle_arrival_edge {D : PD} (o : D.Orientation) (d : D.Dart) :
    (nextPass D).SameCycle (arrival o d) (arrival o (D.edge d)) := by
  cases h : o.out d
  · have e := nextPass_arrival_edge o h
    rw [arrival_of_out_eq_false o h]
    exact (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact e⟩)
  · have h' : o.out (D.edge d) = false := by rw [o.out_edge, h]; rfl
    have e : arrival o d = D.opp d := by unfold arrival; rw [if_pos h]
    rw [arrival_of_out_eq_false o h', e]
    refine ⟨1, ?_⟩
    rw [zpow_one, nextPass_apply, D.opp_opp]

/-- Following a strand through its passages stays on one component. -/
theorem componentOf_zpow_nextPass (D : PD) (k : ℤ) (i : D.Dart) :
    D.componentOf ((nextPass D ^ k) i) = D.componentOf i := by
  induction k using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, nextPass_apply, D.componentOf_edge,
      D.componentOf_opp]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have e := congrArg D.componentOf ((nextPass D).apply_symm_apply i)
    rw [nextPass_apply, D.componentOf_edge, D.componentOf_opp] at e
    exact e

/-- Two darts lie on one component exactly when their arrival darts lie on one cycle of
passages. -/
theorem componentOf_eq_iff_sameCycle_arrival {D : PD} (o : D.Orientation) (d d' : D.Dart) :
    D.componentOf d = D.componentOf d' ↔
      (nextPass D).SameCycle (arrival o d) (arrival o d') := by
  constructor
  · intro h
    have key := D.eq_of_componentOf_eq
      (fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid (nextPass D)) (arrival o x)))
      (fun x => Quotient.sound (Equiv.Perm.SameCycle.symm (sameCycle_arrival_edge o x)))
      (fun x => by rw [arrival_opp]) h
    exact Quotient.exact key
  · rintro ⟨k, hk⟩
    have h1 : ∀ x, D.componentOf (arrival o x) = D.componentOf x := fun x => by
      rcases arrival_eq_or o x with e | e
      · rw [e]
      · rw [e, D.componentOf_opp]
    rw [← h1 d, ← h1 d', ← hk, componentOf_zpow_nextPass]

end KauffmanDescent

end FurtherProofs.RationalSurgery.LinkPoly
