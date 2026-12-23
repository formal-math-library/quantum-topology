import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Count

/-!
# Words in two letters that arise by doublings and exchanges

A word in two letters in which both occur arises from the word of the two letters by doubling
letters and by replacing the first letter, followed by the second, by the second, followed by the
first.  The same holds for finite families of words.

## Main results

* `FurtherTheorems.GraphHQFT.words_induction`
-/

open Function

namespace FurtherTheorems.GraphHQFT

section Words

variable {q : List Bool → Prop}

/-- A letter moves to the front of a run of the other one. -/
theorem word_move_front (h : ∀ Y Y', q (Y ++ true :: false :: Y') → q (Y ++ false :: true :: Y'))
    (n : ℕ) (X Y : List Bool) (hq : q (X ++ (List.replicate n true ++ false :: Y))) :
    q (X ++ false :: (List.replicate n true ++ Y)) := by
  induction n generalizing X with
  | zero => exact hq
  | succ n ih =>
    refine h X _ ?_
    have := ih (X ++ [true])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    exact this (by simpa [List.replicate_succ] using hq)

/-- Exchanges give every word from the one in order. -/
theorem word_of_sorted (h : ∀ Y Y', q (Y ++ true :: false :: Y') → q (Y ++ false :: true :: Y'))
    (l X : List Bool)
    (hq : q (X ++ (List.replicate (l.count true) true ++ List.replicate (l.count false) false))) :
    q (X ++ l) := by
  induction l generalizing X with
  | nil => simpa using hq
  | cons b l ih =>
    have := ih (X ++ [b])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    refine this ?_
    cases b with
    | true => simpa [List.replicate_succ] using hq
    | false => exact word_move_front h _ X _ (by simpa [List.replicate_succ] using hq)

/-- Doublings and exchanges give every word in which both letters occur. -/
theorem word_of_pair (h₀ : q [true, false])
    (h₁ : ∀ Y Y', q (Y ++ true :: false :: Y') → q (Y ++ false :: true :: Y'))
    (h₂ : ∀ Y b Y', q (Y ++ b :: Y') → q (Y ++ b :: b :: Y')) {l : List Bool}
    (hl : ∀ b, b ∈ l) : q l := by
  have hr : ∀ a b : ℕ, q (List.replicate (a + 1) true ++ List.replicate (b + 1) false) := by
    intro a b
    induction a with
    | zero =>
      induction b with
      | zero => exact h₀
      | succ b ih => exact h₂ [true] false (List.replicate b false) ih
    | succ a ih => exact h₂ [] true _ ih
  refine word_of_sorted h₁ l [] ?_
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (List.count_pos_iff.2 (hl true)).ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (List.count_pos_iff.2 (hl false)).ne'
  rw [ha, hb]
  exact hr a b

end Words

/-- **Finite families of words** in which both letters occur arise from the constant family of the
word of the two letters by doublings and exchanges. -/
theorem words_induction {H : Type*} [Finite H] [DecidableEq H] {p : (H → List Bool) → Prop}
    (h₀ : p fun _ => [true, false])
    (h₁ : ∀ m h Y Y', p (update m h (Y ++ true :: false :: Y')) →
      p (update m h (Y ++ false :: true :: Y')))
    (h₂ : ∀ m h Y b Y', p (update m h (Y ++ b :: Y')) → p (update m h (Y ++ b :: b :: Y')))
    {m : H → List Bool} (hm : ∀ h b, b ∈ m h) : p m := by
  have := Fintype.ofFinite H
  have key : ∀ s : Finset H, p fun h => if h ∈ s then m h else [true, false] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h₀
    | insert h s hs ih =>
      have e : (fun h' => if h' ∈ insert h s then m h' else [true, false]) =
          update (fun h' => if h' ∈ s then m h' else [true, false]) h (m h) := by
        funext h'
        by_cases hh : h' = h
        · subst hh
          simp
        · simp [hh]
      rw [e]
      refine word_of_pair (q := fun l => p (update _ h l)) ?_ (h₁ _ h) (h₂ _ h) (hm h)
      rwa [update_eq_self_iff.2 (by simp [hs])]
  simpa using key Finset.univ

end FurtherTheorems.GraphHQFT
