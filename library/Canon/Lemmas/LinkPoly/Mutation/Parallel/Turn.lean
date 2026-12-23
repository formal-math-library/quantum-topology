/-
Turns of the disc of a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Marked

/-!
# Turns of the disc of a marked code

A half turn of a disc about the axis through its centre shifts the numbers of the marked
crossings.  A half turn about an axis in the plane reflects the plane and exchanges over and
under at all crossings other than those of the circle, which stays on top.  A turn that carries
the entering points to the leaving ones is followed by the reversal of all strands but the
circle.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.rotate`, `LinkPoly.Mutation.MarkedCode.turnOver`,
  `LinkPoly.Mutation.MarkedCode.reverse`: the three operations.
-/

namespace LinkPoly

namespace Mutation

open Diagram

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-! ### Rotation -/

/-- The marked code with the numbers of the marked crossings shifted by `k`. -/
@[reducible]
def rotate (k : ZMod N) : MarkedCode N where
  code := T.code
  ori := T.ori
  mark p := T.mark (p + k)
  inner := T.inner
  mark_injective _ _ e := add_right_cancel (T.mark_injective e)
  edge_circle p := by rw [T.edge_circle, add_right_comm]
  edge_region d := by
    have h : ∀ x, regionOf (fun p => T.mark (p + k)) T.inner x = T.region x := fun x => by
      by_cases hm : T.IsMarked x.1
      · obtain ⟨p, hp⟩ := hm
        exact (if_pos ⟨p - k, show T.mark (p - k + k) = x.1 by rw [sub_add_cancel, hp]⟩).trans
            (if_pos ⟨p, hp⟩).symm
      · exact (if_neg fun ⟨p, hp⟩ => hm ⟨p + k, hp⟩).trans (if_neg hm).symm
    rw [h, h, T.region_edge]
  circle_over p := T.circle_over (p + k)
  circle_out p := T.circle_out (p + k)

/-! ### Turning over -/

/-- The place of a dart in the reflected plane. -/
def turnDart (d : T.code.Dart) : T.code.Dart :=
  (d.1, -d.2)

/-- The reflection is an involution. -/
@[simp]
theorem turnDart_turnDart (d : T.code.Dart) : T.turnDart (T.turnDart d) = d :=
  Prod.ext rfl (neg_neg _)

/-- The arcs in the reflected plane. -/
def turnEdge (d : T.code.Dart) : T.code.Dart :=
  T.turnDart (T.code.edge (T.turnDart d))

/-- The arcs in the reflected plane are planar. -/
theorem isPlanarPairing_turnEdge : IsPlanarPairing T.turnEdge := by
  have hne : ∀ d, T.turnEdge d ≠ d := fun d e => T.code.edge_ne (T.turnDart d) <| by
    conv_rhs => rw [← e]
    simp [turnEdge]
  refine ⟨fun d => by simp [turnEdge, T.code.edge_edge],
    faceCount_eq_of_flows _ _ hne fun z hz hc => ?_⟩
  obtain ⟨g, hface, hpot⟩ := exists_flow_potential T.code.edge T.code.edge_edge T.code.edge_ne
    ((isPlanarPairing_iff T.code.edge_edge).1 T.code.planar.out) (fun d => z (T.turnDart d))
    (fun d => by rw [← hz]; simp [turnEdge]) fun c => by
      rw [← hc c]
      exact Equiv.sum_comp (Equiv.neg (ZMod 4)) fun i => z (c, i)
  refine ⟨fun d => -g (T.code.edge (T.turnDart d)), fun d => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, T.turnDart x = d := ⟨T.turnDart d, T.turnDart_turnDart d⟩
    generalize hy : T.code.edge x = y
    have e1 : T.turnEdge (T.turnDart x) = T.turnDart y := by simp [turnEdge, hy]
    have e2 : T.turnDart ((T.turnDart y).1, (T.turnDart y).2 + 1) = (y.1, y.2 - 1) :=
      Prod.ext rfl ((neg_add _ _).trans (by simp [turnDart, sub_eq_add_neg]))
    have e3 : ((T.code.edge (T.code.edge (y.1, y.2 - 1))).1,
        (T.code.edge (T.code.edge (y.1, y.2 - 1))).2 + 1) = y := by
      rw [T.code.edge_edge]
      exact Prod.ext rfl (sub_add_cancel _ _)
    simp only [e1, e2, T.turnDart_turnDart]
    rw [← hface (T.code.edge (y.1, y.2 - 1)), e3, hy]
  · have h := hpot (T.turnDart d)
    simp only [T.turnDart_turnDart] at h
    simp only [turnEdge, T.turnDart_turnDart, T.code.edge_edge]
    linarith

/-- The regions in the reflected plane, with the marked crossings in the opposite order. -/
theorem regionOf_turnDart (d : T.code.Dart) :
    regionOf (fun p => T.mark (-p)) T.inner d = T.region (T.turnDart d) := by
  obtain ⟨c, i⟩ := d
  by_cases hm : T.IsMarked c
  · obtain ⟨p, hp⟩ := hm
    refine (if_pos ⟨-p, show T.mark (- -p) = c by rw [neg_neg, hp]⟩).trans ?_
    subst hp
    show (if i = 0 then some true else if i = 2 then some false else none) =
      T.region (T.mark p, -i)
    rw [T.region_mark]
    clear p
    revert i
    decide
  · exact (if_neg fun ⟨p, hp⟩ => hm ⟨-p, hp⟩).trans
      (T.region_of_not_isMarked (d := T.turnDart (c, i)) hm).symm

/-- **The disc turned over about an axis in the plane**: the plane is reflected, the marked
crossings are numbered in the opposite order, and over and under are exchanged away from the
circle. -/
@[reducible]
def turnOver : MarkedCode N where
  code :=
    { numCrossings := T.code.numCrossings
      edge := T.turnEdge
      edge_edge := fun d => by simp [turnEdge, T.code.edge_edge]
      edge_ne := fun d e => T.code.edge_ne (T.turnDart d) <| by
        conv_rhs => rw [← e]
        simp [turnEdge]
      isOver := fun d => T.code.isOver (T.turnDart d) != decide (¬ T.IsMarked d.1)
      isOver_rot := fun c i => by
        have h := T.code.isOver_rot c (-(i + 1))
        rw [show -(i + 1) + 1 = -i by abel] at h
        simp only [turnDart]
        rw [h]
        cases T.code.isOver (c, -(i + 1)) <;> cases decide (¬ T.IsMarked c) <;> rfl
      loops := T.code.loops
      planar := ⟨T.isPlanarPairing_turnEdge⟩ }
  ori :=
    { out := fun d => T.ori.out (T.turnDart d) != decide (T.region (T.turnDart d) = none)
      out_edge := fun d => by
        simp only [turnEdge, T.turnDart_turnDart, T.ori.out_edge, T.region_edge]
        cases T.ori.out (T.turnDart d) <;>
          cases decide (T.region (T.turnDart d) = none) <;> rfl
      out_opp := fun d => by
        obtain ⟨c, i⟩ := d
        have e : T.turnDart (c, i + 2) = T.code.opp (T.turnDart (c, i)) := by
          have key : ∀ j : ZMod 4, -(j + 2) = -j + 2 := by decide
          exact Prod.ext rfl (key i)
        have hr : T.region (T.code.opp (T.turnDart (c, i))) = none ↔
            T.region (T.turnDart (c, i)) = none := by
          by_cases hm : T.IsMarked c
          · obtain ⟨p, rfl⟩ := hm
            show T.region (T.mark p, -i + 2) = none ↔ T.region (T.mark p, -i) = none
            rw [T.region_mark, T.region_mark]
            clear e
            revert i
            decide
          · rw [T.region_of_not_isMarked (d := T.code.opp (T.turnDart (c, i))) hm,
              T.region_of_not_isMarked (d := T.turnDart (c, i)) hm]
            simp
        show (T.ori.out (T.turnDart (c, i + 2)) !=
          decide (T.region (T.turnDart (c, i + 2)) = none)) =
          !(T.ori.out (T.turnDart (c, i)) != decide (T.region (T.turnDart (c, i)) = none))
        simp only [e, T.ori.out_opp, decide_eq_decide.2 hr]
        cases T.ori.out (T.turnDart (c, i)) <;>
          cases decide (T.region (T.turnDart (c, i)) = none) <;> rfl
      loopDir := T.ori.loopDir }
  mark p := T.mark (-p)
  inner := T.inner
  mark_injective _ _ e := neg_injective (T.mark_injective e)
  edge_circle p := by
    show T.turnEdge _ = _
    simp only [turnEdge, turnDart, show -(3 : ZMod 4) = 1 from rfl, T.edge_circle', neg_add']
  edge_region d := by
    show regionOf (fun p => T.mark (-p)) T.inner (T.turnEdge d) =
      regionOf (fun p => T.mark (-p)) T.inner d
    rw [T.regionOf_turnDart, T.regionOf_turnDart]
    simp [turnEdge]
  circle_over p := by
    have h := T.code.isOver_rot (T.mark (-p))
    show (T.code.isOver (T.mark (-p), -1) != decide (¬ T.IsMarked (T.mark (-p)))) = true
    rw [show (-1 : ZMod 4) = 1 + 1 + 1 from rfl, h, h, T.circle_over]
    simp [T.isMarked_mark]
  circle_out p := by
    show (T.ori.out (T.mark (-p), -3) != _) = true
    simp only [turnDart, show -(3 : ZMod 4) = 1 from rfl, T.out_mark, T.region_mark]
    simp +decide

/-! ### Reversal -/

/-- The marked code with all strands but the circle reversed. -/
@[reducible]
def reverse : MarkedCode N where
  code := T.code
  ori :=
    { out := fun d => T.ori.out d == decide (T.region d = none)
      out_edge := fun d => by
        simp only [T.ori.out_edge, T.region_edge]
        cases T.ori.out d <;> cases decide (T.region d = none) <;> rfl
      out_opp := fun d => by
        have hr : T.region (T.code.opp d) = none ↔ T.region d = none := by
          obtain ⟨c, i⟩ := d
          by_cases hm : T.IsMarked c
          · obtain ⟨p, rfl⟩ := hm
            show T.region (T.mark p, i + 2) = none ↔ T.region (T.mark p, i) = none
            rw [T.region_mark, T.region_mark]
            revert i
            decide
          · rw [T.region_of_not_isMarked (d := T.code.opp (c, i)) hm,
              T.region_of_not_isMarked (d := (c, i)) hm]
            simp
        simp only [T.ori.out_opp, decide_eq_decide.2 hr]
        cases T.ori.out d <;> cases decide (T.region d = none) <;> rfl
      loopDir := fun k => !T.ori.loopDir k }
  mark := T.mark
  inner := T.inner
  mark_injective := T.mark_injective
  edge_circle := T.edge_circle
  edge_region := T.edge_region
  circle_over := T.circle_over
  circle_out p := by
    show (T.ori.out (T.mark p, 3) == _) = true
    rw [T.circle_out, T.region_mark]
    rfl

end MarkedCode

end Mutation

end LinkPoly
