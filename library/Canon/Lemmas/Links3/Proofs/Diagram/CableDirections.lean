import Canon.Lemmas.ColoredJones.Tail.CableTails
import Canon.Published3.Diagram.CableOrientation

/-!
# Two orientations of a cable

The computation of the tail of the coloured Jones polynomial directs the strands of a blackboard
cable like those of the diagram, and all circles without crossings alike. The parallel orientation
also keeps the directions of the circles.

## Main results

* `Published3.Links.CableDirections.out_cableOrientation`: the strands through the crossings have
  the same directions.
* `Published3.Links.CableDirections.cableOrientation_eq_iff`: the two orientations are equal if and
  only if no circle with the direction `false` is copied; this is the case for every diagram of
  which every component has a crossing.
-/

open Diagram

namespace Published3.Links.CableDirections

variable (D : PD) (o : D.Orientation) (m : D.Component → ℕ)

/-- At the crossings of the cable both orientations direct the strands in the same way. -/
theorem out_cableOrientation :
    (D.cableOrientation o m).out = (Published3.cableOrientation o m).out :=
  rfl

/-- The copies of the circles with the direction `false` are circles of the cable. -/
theorem sum_le_loops_cable :
    ∑ k, (if o.loopDir k then 0 else m (D.loopComponent k)) ≤ (D.cable m).loops := by
  have hsum : ∀ F : D.Component → ℕ, ∑ k, F (D.loopComponent k) ≤ ∑ i, F i := fun F =>
    (Nat.le_add_left _ _).trans_eq (Fintype.sum_sum_type F).symm
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hsum fun i =>
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 then m i else 0)
  have hk : ∀ d : D.Dart, D.componentOf d = D.loopComponent k → ¬ D.InCable m d.1 :=
    fun d hd => absurd hd Sum.inl_ne_inr
  rw [if_pos hk]
  split_ifs
  exacts [Nat.zero_le _, le_rfl]

/-- **The orientations of a cable**: the one that gives all circles the direction `true` is the
parallel orientation if and only if there are no copies of circles with the direction `false`. -/
theorem cableOrientation_eq_iff :
    D.cableOrientation o m = Published3.cableOrientation o m ↔
      ∀ k, o.loopDir k = false → m (D.loopComponent k) = 0 := by
  have key : (∑ k, if o.loopDir k then 0 else m (D.loopComponent k)) = 0 ↔
      ∀ k, o.loopDir k = false → m (D.loopComponent k) = 0 := by
    rw [Finset.sum_eq_zero_iff]
    refine forall_congr' fun k => ?_
    cases o.loopDir k <;> simp
  rw [← key]
  constructor
  · intro h
    by_contra h0
    have hl := (Nat.pos_of_ne_zero h0).trans_le (sum_le_loops_cable D o m)
    have h1 : true = decide (_ ≤ 0) := congrArg (fun q => q.loopDir ⟨0, hl⟩) h
    exact h0 (Nat.le_zero.1 (of_decide_eq_true h1.symm))
  · intro h
    have h1 : (D.cableOrientation o m).loopDir = (Published3.cableOrientation o m).loopDir :=
      funext fun l => (decide_eq_true (h.trans_le (Nat.zero_le _))).symm
    rw [PD.cableOrientation, Published3.cableOrientation] at h1 ⊢
    congr 1

end Published3.Links.CableDirections
