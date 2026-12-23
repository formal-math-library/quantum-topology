/-
Lists of the events of a level, their numbering and the gauge of their references.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventCircles
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith

/-!
# The gauge of the references at a level

The events of a level are points that are marked as going up or coming down, in a fixed order, and
the references join the ups and the downs of equal number.  The gauge of the level adds, over the
ups, the excess of ups over downs before them.  A pair of neighbouring events changes it by the
excess before the pair, less one if the down comes first.

* `GlFoam.eventPoints`, `GlFoam.eventExcess`, `GlFoam.eventGauge`.
* `GlFoam.eventGauge_insert`: the gauge after a pair is inserted.
* `GlFoam.getElem_append_cons_succAbove`: the numbering after a birth.
-/

namespace GlFoam

variable {α : Type*}

/-- The points of the ups, or of the downs, in their order. -/
def eventPoints (up : Bool) : List (Bool × α) → List α
  | [] => []
  | x :: L => if x.1 = up then x.2 :: eventPoints up L else eventPoints up L

/-- The number of ups less that of downs. -/
def eventExcess (L : List (Bool × α)) : ℤ :=
  (eventPoints true L).length - (eventPoints false L).length

/-- The gauge: the sum over the ups of the excess before them, which starts at `e`. -/
def eventGauge : ℤ → List (Bool × α) → ℤ
  | _, [] => 0
  | e, x :: L => if x.1 then e + eventGauge (e + 1) L else eventGauge (e - 1) L

/-- The points of a concatenation of events are concatenated. -/
theorem eventPoints_append (up : Bool) (A B : List (Bool × α)) :
    eventPoints up (A ++ B) = eventPoints up A ++ eventPoints up B := by
  induction A with
  | nil => rfl
  | cons x A ih => simp only [List.cons_append, eventPoints, ih]; split_ifs <;> simp

/-- The excess is additive under concatenation. -/
theorem eventExcess_append (A B : List (Bool × α)) :
    eventExcess (A ++ B) = eventExcess A + eventExcess B := by
  simp only [eventExcess, eventPoints_append, List.length_append]
  push_cast
  exact add_sub_add_comm _ _ _ _

/-- The gauge of a concatenation starts the second part at the accumulated excess. -/
theorem eventGauge_append (e : ℤ) (A B : List (Bool × α)) :
    eventGauge e (A ++ B) = eventGauge e A + eventGauge (e + eventExcess A) B := by
  induction A generalizing e with
  | nil => simp [eventGauge, eventExcess, eventPoints]
  | cons x A ih =>
    obtain ⟨b, p⟩ := x
    cases b <;>
      simp only [List.cons_append, eventGauge, eventExcess, eventPoints, ih, if_true, if_false,
        Bool.false_eq_true, reduceCtorEq, List.length_cons, add_assoc] <;>
      congr 2 <;> push_cast <;> ring_nf

/-- A pair of neighbouring events adds its excess to the gauge, less one if the down comes
first. -/
theorem eventGauge_insert (e : ℤ) (A B : List (Bool × α)) (b : Bool) (x y : α) :
    eventGauge e (A ++ (b, x) :: (!b, y) :: B) =
      eventGauge e (A ++ B) + (e + eventExcess A) - if b then 0 else 1 := by
  rw [eventGauge_append, eventGauge_append]
  cases b <;> simp [eventGauge] <;> omega

/-- The numbering after a birth: the new point has its number, and the others keep their order. -/
theorem getElem_append_cons_succAbove (A B : List α) (x : α) {n : ℕ}
    (hn : (A ++ B).length = n) (p : Fin (n + 1)) (hp : (p : ℕ) = A.length) :
    (A ++ x :: B)[(p : ℕ)]'(by simp [hp]) = x ∧
      ∀ a : Fin n, (A ++ x :: B)[(p.succAbove a : ℕ)]'(by
        have := (p.succAbove a).isLt
        simp only [List.length_append, List.length_cons] at hn ⊢
        omega) = (A ++ B)[(a : ℕ)]'(by omega) := by
  refine ⟨by simp [hp], fun a => ?_⟩
  rcases lt_or_ge (a : ℕ) A.length with h | h
  · have e : (p.succAbove a : ℕ) = a := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hp, h])]
      rfl
    simp only [e]
    rw [List.getElem_append_left h, List.getElem_append_left h]
  · have e : (p.succAbove a : ℕ) = a + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hp, h])]
      rfl
    simp only [e]
    rw [List.getElem_append_right (by omega), List.getElem_append_right h]
    simp [show (a : ℕ) + 1 - A.length = (a - A.length) + 1 by omega]

end GlFoam
