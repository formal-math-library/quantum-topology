/-
The circle of inner arcs of a smoothed side of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleRing

/-!
# The circle inside a third move

If the smoothing of a side of a third move has a circle, then it has one, made of all the inner
arcs, and the other smoothing of any crossing leads out of it.

## Main results

* `ClarkMorrisonWalker.Triangle.isInnerCircle_moveSide`
* `ClarkMorrisonWalker.Triangle.card_loop_moveSide_le`: there is at most one circle.
-/

open Function Sum

namespace ClarkMorrisonWalker

open BarNatan

section Hole

variable {k : List Bool} (L : OrientedTangleDiagram k)

/-- The inner arcs form one circle of the smoothed picture, and the other smoothing of any crossing
leads from it to an arc that leaves the disk. -/
def IsInnerCircle (v : L.State) : Prop :=
  (∀ u, IsInnerDart L u → IsInnerDart L (smoothMate L v u)) ∧
    (∃ u₀, IsInnerDart L u₀ ∧ ∀ u, IsInnerDart L u → ∃ n : Fin 3,
      u = (smoothMate L v ∘ innerMate L)^[n] u₀ ∨
        u = innerMate L ((smoothMate L v ∘ innerMate L)^[n] u₀)) ∧
    ∀ c, ∃ p : ZMod 4, IsInnerDart L (c, p) ∧ ¬IsInnerDart L (smoothMate L (fun i => !v i) (c, p))

/-- Whether the inner arcs form one circle can be decided. -/
instance instDecidableIsInnerCircle (v : L.State) : Decidable (IsInnerCircle L v) := by
  unfold IsInnerCircle
  infer_instance

end Hole

namespace Triangle

open BarNatan.OrientedTangleDiagram (triangle triangle')

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- The circles of a smoothing of the first triangle, counted in the model. -/
theorem card_loop_triangle (v : (triangle h a b c).State) :
    Fintype.card ((triangle h a b c).smoothing v).Loop =
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop := by
  rw [show (triangle h a b c).smoothing v = _ from
    (TangleDiagram.triangle h).smoothing_eq_overState v]
  exact (triModelL_isTriModel _).2

/-- The circles of a smoothing of the second triangle, counted in the model. -/
theorem card_loop_triangle' (v : (triangle' h a b c).State) :
    Fintype.card ((triangle' h a b c).smoothing v).Loop =
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop := by
  rw [show (triangle' h a b c).smoothing v = _ from
    (TangleDiagram.triangle' h).smoothing_eq_overState v]
  exact (triModelR_isTriModel _).2

/-- If a smoothing of a side of a move has a circle, the inner arcs form it. -/
theorem isInnerCircle_moveSide (side : Bool) {v : (moveSide h a b c side).1.State}
    (hl : Nonempty ((moveSide h a b c side).1.smoothing v).Loop) :
    IsInnerCircle (moveSide h a b c side).1 v := by
  cases side
  · have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
        Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop ≠ 0 →
          v = triangleCircle (heights h) := by
      decide +kernel
    obtain rfl : v = triangleCircle (heights h) := key h v fun h0 =>
      (Fintype.card_eq_zero_iff.1 ((card_loop_triangle h a b c v).trans h0)).false hl.some
    have key : ∀ h : Equiv.Perm (Fin 3),
        IsInnerCircle (triangle h true true true) (triangleCircle (heights h)) := fun h => by
      refine @of_decide_eq_true _ (instDecidableIsInnerCircle (triangle h true true true) _) ?_
      revert h
      decide +kernel
    exact key h
  · have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
        Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop ≠ 0 →
          v = triangleCircle (heights h) := by
      decide +kernel
    obtain rfl : v = triangleCircle (heights h) := key h v fun h0 =>
      (Fintype.card_eq_zero_iff.1 ((card_loop_triangle' h a b c v).trans h0)).false hl.some
    have key : ∀ h : Equiv.Perm (Fin 3),
        IsInnerCircle (triangle' h true true true) (triangleCircle (heights h)) := fun h => by
      refine @of_decide_eq_true _ (instDecidableIsInnerCircle (triangle' h true true true) _) ?_
      revert h
      decide +kernel
    exact key h

/-- A smoothing of a side of a move has at most one circle. -/
theorem card_loop_moveSide_le (side : Bool) (v : (moveSide h a b c side).1.State) :
    Nat.card ((moveSide h a b c side).1.smoothing v).Loop ≤ 1 := by
  cases side
  · have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
        Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop ≤ 1 := by
      decide +kernel
    exact (Nat.card_eq_fintype_card.trans (card_loop_triangle h a b c v)).trans_le (key h v)
  · have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
        Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop ≤ 1 := by
      decide +kernel
    exact (Nat.card_eq_fintype_card.trans (card_loop_triangle' h a b c v)).trans_le (key h v)

end Triangle

end ClarkMorrisonWalker
