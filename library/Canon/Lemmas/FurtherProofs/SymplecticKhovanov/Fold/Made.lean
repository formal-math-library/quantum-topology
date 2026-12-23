/-
Submanifolds made from another one by small arcs and half twists.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcCalculus
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Calculus

/-!
# Submanifolds made by a word

A word of small arcs and half twists makes graded submanifolds over more points from a given one.

## Main definitions

* `SeidelSmith.halfTwist n j b`: the half twist of two neighbouring points.
* `SeidelSmith.IsMade A u L`: the word `u` makes `L` from `A`.
-/

open Braid

namespace SeidelSmith

/-- The half twist of the points `j` and `j + 1`, or its inverse; the trivial braid if there are no
such points. -/
def halfTwist (n j : ℕ) (b : Bool) : BraidGroup (2 * n) :=
  if h : j < 2 * n - 1 then BraidGroup.mk (2 * n) (FreeGroup.mk [(⟨j, h⟩, b)]) else 1

/-- `L` is made from `A` by the small arcs and half twists of the word, the last one first. -/
inductive IsMade {n : ℕ} (A : GradedSubmanifold n) :
    List (ℕ ⊕ ℕ × Bool) → ∀ {m : ℕ}, GradedSubmanifold m → Prop
  | nil : IsMade A [] A
  | arc {u i m} {B : GradedSubmanifold m} {L : GradedSubmanifold (m + 1)} (hi : i ≤ 2 * m)
      (h : IsMade A u B) (h' : IsArc i B L) : IsMade A (.inl i :: u) L
  | twist {u j b m} {B C : GradedSubmanifold m} (h : IsMade A u B)
      (h' : Carries (halfTwist m j b) B C) : IsMade A (.inr (j, b) :: u) C

theorem halfTwist_of_lt {n j : ℕ} {b : Bool} (h : j < 2 * n - 1) :
    halfTwist n j b = BraidGroup.mk (2 * n) (FreeGroup.mk [(⟨j, h⟩, b)]) := dif_pos h

theorem halfTwist_not (n j : ℕ) (b : Bool) : halfTwist n j (!b) = (halfTwist n j b)⁻¹ := by
  unfold halfTwist
  split_ifs
  · rw [← map_inv, FreeGroup.inv_mk]
    rfl
  · rw [inv_one]

/-- Half twists of points that are far apart commute. -/
theorem halfTwist_comm {n i j : ℕ} (h : i + 2 ≤ j) (b c : Bool) :
    halfTwist n i b * halfTwist n j c = halfTwist n j c * halfTwist n i b := by
  have key : Commute (halfTwist n i true) (halfTwist n j true) := by
    unfold halfTwist
    split_ifs
    · exact BraidGroup.σ_comm h
    all_goals simp
  have hb : ∀ i b, halfTwist n i b = halfTwist n i true ∨
      halfTwist n i b = (halfTwist n i true)⁻¹ := fun i b => by
    cases b
    · exact .inr (halfTwist_not n i true)
    · exact .inl rfl
  rcases hb i b with h1 | h1 <;> rcases hb j c with h2 | h2 <;> rw [h1, h2]
  exacts [key.eq, key.inv_right.eq, key.inv_left.eq, key.inv_inv.eq]

theorem IsMade.le {n m : ℕ} {A : GradedSubmanifold n} {L : GradedSubmanifold m}
    {u : List (ℕ ⊕ ℕ × Bool)} (h : IsMade A u L) : n ≤ m := by
  induction h with
  | nil => exact le_rfl
  | arc _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | twist _ _ ih => exact ih

end SeidelSmith
