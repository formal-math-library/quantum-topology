/-
The numbers of rows below a height, and lists of events whose list of jumps is a concatenation.
-/
import Canon.Lemmas.Grid.JumpWordOrder

/-!
# Counting the rows below a height

The jump of an event is read off from the numbers of rows below its two heights.  This file
states the rules for the rank `Grid.Events.rank` of a height for these numbers themselves, which
is the form in which they occur when the jumps of a list of events are computed, and shows that
a list of events whose list of jumps is a concatenation is a concatenation of lists of events.
-/

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H]

/-- The number of the elements of a finite set below a height grows with the height. -/
theorem card_filter_lt_mono (T : Finset H) {y w : H} (h : y ≤ w) :
    (T.filter (· < y)).card ≤ (T.filter (· < w)).card :=
  rank_mono T h

/-- An element of a finite set has fewer elements of the set below it than any greater
height. -/
theorem card_filter_lt_strict {T : Finset H} {z w : H} (hz : z ∈ T) (h : z < w) :
    (T.filter (· < z)).card < (T.filter (· < w)).card :=
  rank_lt_rank hz h

/-- Adding a new element to a finite set adds one to the number of the elements below a height
exactly if the new element lies below that height. -/
theorem card_filter_lt_insert {T : Finset H} {o : H} (ho : o ∉ T) (y : H) :
    ((insert o T).filter (· < y)).card = (T.filter (· < y)).card + if o < y then 1 else 0 :=
  rank_insert ho y

/-- Removing an element from a finite set takes one from the number of the elements below a
height exactly if the element lies below that height. -/
theorem card_filter_lt_erase {T : Finset H} {x : H} (hx : x ∈ T) (y : H) :
    ((T.erase x).filter (· < y)).card + (if x < y then 1 else 0) = (T.filter (· < y)).card :=
  (rank_erase hx y).symm

/-- A list of jumps that is a concatenation comes from a concatenation of lists of events. -/
theorem exists_of_jw_eq_append {A : Finset H} {E : List (H × H)}
    {J₁ J₂ : List (ℕ × ℕ × Bool)} (h : jw A E = J₁ ++ J₂) :
    ∃ L₁ L₂, E = L₁ ++ L₂ ∧ jw A L₁ = J₁ ∧ jw (after A L₁) L₂ = J₂ := by
  induction J₁ generalizing A E with
  | nil => exact ⟨[], E, rfl, rfl, h⟩
  | cons s J ih =>
    cases E with
    | nil => simp [jw] at h
    | cons e E =>
      simp only [jw, List.cons_append, List.cons.injEq] at h
      obtain ⟨L₁, L₂, rfl, h1, h2⟩ := ih h.2
      exact ⟨e :: L₁, L₂, rfl, by simp [jw, h.1, h1], h2⟩

end Events

end Grid
