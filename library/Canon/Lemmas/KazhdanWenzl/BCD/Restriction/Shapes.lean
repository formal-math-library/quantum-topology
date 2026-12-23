/-
The diagrams one box away from a column and from a hook of one column.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# Columns, hooks and their neighbours

* `TubaWenzl.adjacent_colDiagram_iff`: the neighbours of `[1 ^ (n + 1)]` are `[1 ^ n]`,
  `[1 ^ (n + 2)]` and `[2, 1 ^ n]`.
* `TubaWenzl.sum_boxNbr_colDiagram`: a sum over those that belong to a label set.
* `TubaWenzl.eq_colHook_of_adjacent`: the diagrams in between the hook `[2, 1 ^ j]` and
  `[2, 1 ^ (j + 2)]`.
* `TubaWenzl.colDiagram_two` and its companions: the small cases.
-/

namespace TubaWenzl

open KazhdanWenzl YoungDiagram

/-- The column without boxes is empty. -/
theorem colDiagram_zero : colDiagram 0 = ⊥ :=
  YoungDiagram.eq_bot_of_card_eq_zero (card_colDiagram 0)

/-- The column of one box is the box. -/
theorem colDiagram_one : colDiagram 1 = oneBox :=
  YoungDiagram.ext (by decide)

/-- The column of two boxes is `[1, 1]`. -/
theorem colDiagram_two : colDiagram 2 = twoCol :=
  YoungDiagram.ext (by decide)

/-- The column of three boxes is `[1, 1, 1]`. -/
theorem colDiagram_three : colDiagram 3 = threeCol :=
  YoungDiagram.ext (by decide)

/-- The first hook of the family is the row `[2]`. -/
theorem colHook_zero : colHook 0 = twoRow :=
  YoungDiagram.ext (by decide)

/-- The next hook of the family is `[2, 1]`. -/
theorem colHook_one : colHook 1 = hookThree :=
  YoungDiagram.ext (by decide)

/-- A hook of the family lies in the next one. -/
theorem colHook_le_succ (j : ℕ) : colHook j ≤ colHook (j + 1) := fun x hx => by
  rw [mem_colHook] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr h

/-- Consecutive columns are adjacent. -/
theorem adjacent_colDiagram_succ (n : ℕ) : Adjacent (colDiagram n) (colDiagram (n + 1)) :=
  Or.inl ⟨colDiagram_le_succ n, by rw [card_colDiagram, card_colDiagram]⟩

/-- A column is adjacent to the hook with one more box in the first row. -/
theorem adjacent_colHook (n : ℕ) : Adjacent (colDiagram (n + 1)) (colHook n) :=
  Or.inl ⟨colDiagram_le_colHook n, by rw [card_colDiagram, card_colHook]⟩

/-- Consecutive hooks of the family are adjacent. -/
theorem adjacent_colHook_succ (n : ℕ) : Adjacent (colHook n) (colHook (n + 1)) :=
  Or.inl ⟨colHook_le_succ n, by rw [card_colHook, card_colHook]⟩

/-- Diagrams whose numbers of boxes do not differ by one are not one box apart. -/
theorem not_adjacent_of_card {μ ν : YoungDiagram}
    (h : ν.card ≠ μ.card + 1 ∧ μ.card ≠ ν.card + 1) : ¬ Adjacent μ ν :=
  fun e => e.elim (fun e => h.1 e.2) fun e => h.2 e.2

/-- A column does not contain the box `(0, 1)`. -/
theorem not_colHook_le_colDiagram (i j : ℕ) : ¬ colHook i ≤ colDiagram j := fun h => by
  simpa using mem_colDiagram.1 (h (mem_colHook.2 (Or.inr rfl)))

/-- No hook of the family is a column. -/
theorem colHook_ne_colDiagram (i j : ℕ) : colHook i ≠ colDiagram j :=
  fun h => not_colHook_le_colDiagram i j h.le

/-- A column determines its number of boxes. -/
theorem colDiagram_injective : Function.Injective colDiagram := fun i j h => by
  simpa [card_colDiagram] using congrArg YoungDiagram.card h

/-- A hook is not one box away from a column that is longer. -/
theorem not_adjacent_colHook_colDiagram (i : ℕ) :
    ¬ Adjacent (colHook i) (colDiagram (i + 3)) := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact not_colHook_le_colDiagram _ _ h
  · rw [card_colDiagram, card_colHook] at h
    omega

/-- The neighbours of a column. -/
theorem adjacent_colDiagram_iff (n : ℕ) (ν : YoungDiagram) :
    Adjacent (colDiagram (n + 1)) ν ↔
      ν = colDiagram n ∨ ν = colDiagram (n + 2) ∨ ν = colHook n := by
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · rw [card_colDiagram] at hc
      exact Or.inr (eq_of_colDiagram_le hle hc)
    · rw [card_colDiagram] at hc
      exact Or.inl (eq_colDiagram_of_le hle (by omega))
  · rintro (rfl | rfl | rfl)
    · exact (adjacent_colDiagram_succ n).symm
    · exact adjacent_colDiagram_succ (n + 1)
    · exact adjacent_colHook n

/-- The neighbour of the empty diagram. -/
theorem adjacent_colDiagram_zero_iff (ν : YoungDiagram) :
    Adjacent (colDiagram 0) ν ↔ ν = colDiagram 1 := by
  rw [colDiagram_zero, colDiagram_one]
  exact oneBox_bot_iff ν

/-- A diagram one box above a hook and below a longer one is the hook in between. -/
theorem eq_colHook_of_adjacent {j : ℕ} {ρ : YoungDiagram} (h : Adjacent (colHook j) ρ)
    (h' : Adjacent ρ (colHook (j + 2))) : ρ = colHook (j + 1) := by
  rw [Adjacent, card_colHook] at h
  rw [Adjacent, card_colHook] at h'
  rcases h with ⟨hle, hc⟩ | ⟨-, hc⟩
  swap
  · omega
  rcases h' with ⟨hle', -⟩ | ⟨-, hc'⟩
  swap
  · omega
  refine (eq_of_le_of_card_le (fun x hx => ?_) (by rw [hc, card_colHook])).symm
  obtain ⟨a, b⟩ := x
  rw [mem_colHook] at hx
  rcases hx with ⟨rfl, ha⟩ | hx
  swap
  · exact hle (mem_colHook.2 (Or.inr hx))
  by_contra hmem
  -- otherwise `ρ` has at most `a + 1` boxes
  have hsub : ρ.cells ⊆ insert (0, 1) (colDiagram a).cells := fun y hy => by
    obtain ⟨c, d⟩ := y
    rw [mem_cells] at hy
    rw [Finset.mem_insert, mem_cells, mem_colDiagram]
    rcases mem_colHook.1 (hle' hy) with ⟨rfl, -⟩ | hy'
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hlt
      exact hmem (ρ.up_left_mem (Nat.le_of_not_lt hlt) le_rfl hy)
    · exact Or.inl hy'
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [show (colDiagram a).cells.card = a from card_colDiagram a,
    show ρ.cells.card = j + 3 from hc] at this
  omega

variable {S : Set YoungDiagram} {M : Type*} [AddCommMonoid M]

open Classical in
/-- A sum over the neighbours of a column in a label set. -/
theorem sum_boxNbr_colDiagram {n : ℕ} [Fintype {ν // ν ∈ S ∧ Adjacent (colDiagram (n + 1)) ν}]
    (hn : colDiagram n ∈ S) (f : YoungDiagram → M) :
    ∑ ν : {ν // ν ∈ S ∧ Adjacent (colDiagram (n + 1)) ν}, f ν.1 =
      f (colDiagram n) + (if colDiagram (n + 2) ∈ S then f (colDiagram (n + 2)) else 0) +
        (if colHook n ∈ S then f (colHook n) else 0) := by
  rw [← Finset.sum_subtype
    (({colDiagram n, colDiagram (n + 2), colHook n} : Finset YoungDiagram).filter (· ∈ S))
    (fun x => by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        adjacent_colDiagram_iff]
      exact and_comm), Finset.sum_filter, Finset.sum_insert, Finset.sum_pair, if_pos hn, add_assoc]
  · exact fun h => colHook_ne_colDiagram _ _ h.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := colDiagram_injective h; omega,
      fun h => colHook_ne_colDiagram _ _ h.symm⟩

end TubaWenzl
