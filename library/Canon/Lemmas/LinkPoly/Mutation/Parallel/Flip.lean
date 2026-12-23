/-
The reflection of a marked code that exchanges the two sides of the circle.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Marked

/-!
# The reflection in the circle

The reflection of the sphere in the circle of a marked code exchanges the inside and the outside
and fixes the circle.  Crossings keep their over strands, and the strands other than the circle
are reversed, so that the directions at the marked crossings stay.  In this way every notion for
the inside of a marked code also serves for the outside.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.flip`: the reflected code.
* `LinkPoly.Mutation.MarkedCode.reflectDart`: the relabelling of the darts.
-/

namespace LinkPoly

namespace Mutation

open Diagram

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- The place of a dart after the reflection: the cyclic orders are reversed, and at a marked
crossing the inward and the outward dart change places. -/
def reflectDart (d : T.code.Dart) : T.code.Dart :=
  (d.1, (if T.IsMarked d.1 then 2 else 0) - d.2)

/-- The reflection is an involution. -/
@[simp]
theorem reflectDart_reflectDart (d : T.code.Dart) : T.reflectDart (T.reflectDart d) = d :=
  Prod.ext rfl (sub_sub_cancel _ _)

/-- The reflection keeps the circle and exchanges the two sides. -/
theorem region_reflectDart (d : T.code.Dart) :
    regionOf T.mark (fun c => !T.inner c) d = (T.region (T.reflectDart d)).map (!·) ∧
      (T.region (T.reflectDart d) = none ↔ T.region d = none) := by
  obtain ⟨c, i⟩ := d
  by_cases hm : T.IsMarked c
  · obtain ⟨p, rfl⟩ := hm
    have e : T.reflectDart (T.mark p, i) = (T.mark p, 2 - i) := by
      simp [reflectDart, T.isMarked_mark p]
    rw [e, T.region_mark, T.region_mark, show regionOf T.mark (fun c => !T.inner c) (T.mark p, i) =
      if i = 0 then some true else if i = 2 then some false else none from if_pos
          (T.isMarked_mark p)]
    clear e
    revert i
    decide
  · rw [T.region_of_not_isMarked (d := T.reflectDart (c, i)) hm,
      T.region_of_not_isMarked (d := (c, i)) hm,
      show regionOf T.mark (fun c => !T.inner c) (c, i) = some (!T.inner c) from if_neg hm]
    simp [reflectDart]

/-- The arcs of the reflected code. -/
def flipEdge (d : T.code.Dart) : T.code.Dart :=
  T.reflectDart (T.code.edge (T.reflectDart d))

/-- A pairing conjugated by the reflection is planar. -/
theorem isPlanarPairing_flipEdge : IsPlanarPairing T.flipEdge := by
  have hne : ∀ d, T.flipEdge d ≠ d := fun d e => T.code.edge_ne (T.reflectDart d) <| by
    conv_rhs => rw [← e]
    simp [flipEdge]
  refine ⟨fun d => by simp [flipEdge, T.code.edge_edge],
    faceCount_eq_of_flows _ _ hne fun z hz hc => ?_⟩
  obtain ⟨g, hface, hpot⟩ := exists_flow_potential T.code.edge T.code.edge_edge T.code.edge_ne
    ((isPlanarPairing_iff T.code.edge_edge).1 T.code.planar.out) (fun d => z (T.reflectDart d))
    (fun d => by rw [← hz]; simp [flipEdge]) fun c => by
      rw [← hc c]
      exact Equiv.sum_comp (Equiv.subLeft (if T.IsMarked c then (2 : ZMod 4) else 0))
        fun i => z (c, i)
  refine ⟨fun d => -g (T.code.edge (T.reflectDart d)), fun d => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, T.reflectDart x = d :=
      ⟨T.reflectDart d, T.reflectDart_reflectDart d⟩
    generalize hy : T.code.edge x = y
    have e1 : T.flipEdge (T.reflectDart x) = T.reflectDart y := by simp [flipEdge, hy]
    have e2 : T.reflectDart ((T.reflectDart y).1, (T.reflectDart y).2 + 1) = (y.1, y.2 - 1) := by
      have key : ∀ u v : ZMod 4, u - (u - v + 1) = v - 1 := by decide
      exact Prod.ext rfl (key _ _)
    have e3 : ((T.code.edge (T.code.edge (y.1, y.2 - 1))).1,
        (T.code.edge (T.code.edge (y.1, y.2 - 1))).2 + 1) = y := by
      rw [T.code.edge_edge]
      exact Prod.ext rfl (sub_add_cancel _ _)
    simp only [e1, e2, T.reflectDart_reflectDart]
    rw [← hface (T.code.edge (y.1, y.2 - 1)), e3, hy]
  · have h := hpot (T.reflectDart d)
    simp only [T.reflectDart_reflectDart] at h
    simp only [flipEdge, T.reflectDart_reflectDart, T.code.edge_edge]
    linarith

/-- **The reflected code.** -/
@[reducible]
def flip : MarkedCode N where
  code :=
    { numCrossings := T.code.numCrossings
      edge := T.flipEdge
      edge_edge := fun d => by simp [flipEdge, T.code.edge_edge]
      edge_ne := fun d e => T.code.edge_ne (T.reflectDart d) <| by
        conv_rhs => rw [← e]
        simp [flipEdge]
      isOver := fun d => T.code.isOver (T.reflectDart d)
      isOver_rot := fun c i => by
        have h := T.code.isOver_rot c ((if T.IsMarked c then 2 else 0) - (i + 1))
        simp only [reflectDart]
        rw [show (if T.IsMarked c then (2 : ZMod 4) else 0) - (i + 1) + 1 =
          (if T.IsMarked c then (2 : ZMod 4) else 0) - i by abel] at h
        rw [h, Bool.not_not]
      loops := T.code.loops
      planar := ⟨T.isPlanarPairing_flipEdge⟩ }
  ori :=
    { out := fun d => T.ori.out (T.reflectDart d) == decide (T.region (T.reflectDart d) = none)
      out_edge := fun d => by
        simp only [flipEdge, T.reflectDart_reflectDart, T.ori.out_edge, T.region_edge]
        cases T.ori.out (T.reflectDart d) <;>
          cases decide (T.region (T.reflectDart d) = none) <;> rfl
      out_opp := fun d => by
        obtain ⟨c, i⟩ := d
        have e : T.reflectDart (c, i + 2) = T.code.opp (T.reflectDart (c, i)) := by
          refine Prod.ext rfl ?_
          show _ - (i + 2) = _ - i + 2
          rw [sub_eq_add_neg, neg_add, show (-2 : ZMod 4) = 2 from rfl]
          abel
        have hr : T.region (T.code.opp (T.reflectDart (c, i))) = none ↔
            T.region (T.reflectDart (c, i)) = none := by
          by_cases hm : T.IsMarked c
          · obtain ⟨p, rfl⟩ := hm
            show T.region (T.mark p, _) = none ↔ T.region (T.mark p, _) = none
            rw [T.region_mark, T.region_mark]
            simp only [reflectDart]
            have key : ∀ j : ZMod 4,
                (if j + 2 = 0 then some true else if j + 2 = 2 then some false else none) = none ↔
                  (if j = 0 then some true else if j = 2 then some false else none) = none := by
              decide
            exact key _
          · rw [T.region_of_not_isMarked (d := T.code.opp (T.reflectDart (c, i))) hm,
              T.region_of_not_isMarked (d := T.reflectDart (c, i)) hm]
            simp
        show (T.ori.out (T.reflectDart (c, i + 2)) ==
          decide (T.region (T.reflectDart (c, i + 2)) = none)) =
          !(T.ori.out (T.reflectDart (c, i)) == decide (T.region (T.reflectDart (c, i)) = none))
        simp only [e, T.ori.out_opp, decide_eq_decide.2 hr]
        cases T.ori.out (T.reflectDart (c, i)) <;>
          cases decide (T.region (T.reflectDart (c, i)) = none) <;> rfl
      loopDir := T.ori.loopDir }
  mark := T.mark
  inner c := !T.inner c
  mark_injective := T.mark_injective
  edge_circle p := by
    have e : ∀ (q : ZMod N) (i : ZMod 4), T.reflectDart (T.mark q, i) = (T.mark q, 2 - i) :=
      fun q i => by simp [reflectDart, T.isMarked_mark q]
    show T.flipEdge _ = _
    rw [flipEdge, e, show (2 : ZMod 4) - 3 = 3 from rfl, T.edge_circle, e]
    rfl
  edge_region d := by
    show regionOf T.mark (fun c => !T.inner c) (T.flipEdge d) = regionOf T.mark
        (fun c => !T.inner c) d
    rw [(T.region_reflectDart _).1, (T.region_reflectDart d).1]
    simp [flipEdge]
  circle_over p := by
    show T.code.isOver (T.reflectDart (T.mark p, 1)) = true
    simp only [reflectDart, if_pos (T.isMarked_mark p)]
    exact T.circle_over p
  circle_out p := by
    show (T.ori.out (T.reflectDart (T.mark p, 3)) == _) = true
    simp only [reflectDart, if_pos (T.isMarked_mark p), show (2 : ZMod 4) - 3 = 3 from rfl,
      T.region_mark, T.circle_out]
    rfl

/-- The region of a dart of the reflected code. -/
theorem region_flip (d : T.code.Dart) :
    T.flip.region d = (T.region (T.reflectDart d)).map (!·) :=
  (T.region_reflectDart d).1

/-- The reflection keeps the directions at the marked crossings. -/
theorem dir_flip (p : ZMod N) : T.flip.dir p = T.dir p := by
  show (T.ori.out (T.reflectDart (T.mark p, 0)) == _) = _
  simp only [reflectDart, if_pos (T.isMarked_mark p), sub_zero, T.region_mark, T.out_mark]
  simp +decide

end MarkedCode

end Mutation

end LinkPoly
