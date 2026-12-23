/-
Words in which every letter occurs at two places.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction
import Canon.Published2.ChordDiagram.DoubleOccurrence

/-!
# Double occurrence words in the two parts of the library

The proofs read a word as a function on its places and call it a chord word if every place has
exactly one other place with the same letter. The official notion is that of a list in which every
letter occurs twice.

## Main result

* `Published2.Links.ChordDiagram.isChordWord_iff`: the two notions agree for all words.
-/

namespace Published2.Links.ChordDiagram

open Canon.FiniteType (IsChordWord)
open Published2.ChordDiagram (IsDoubleOccurrence)

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- A letter of a word occurs as often as there are places with it. -/
theorem count_ofFn_eq_card (w : Fin m → α) (a : α) :
    (List.ofFn w).count a = (Finset.univ.filter fun j => w j = a).card := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, ← Finset.filter_val,
    ← Finset.card_def]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)

/-- **The words of the ends of chords agree**: for every word `w` in any alphabet, given by its
letters at the places `0, …, m - 1`, every place has exactly one other place with the same letter,
as `Canon.FiniteType.IsChordWord` asks, exactly when the list of the letters of `w` is a double
occurrence word. -/
theorem isChordWord_iff {w : Fin m → α} : IsChordWord w ↔ IsDoubleOccurrence (List.ofFn w) := by
  have key : ∀ k, (∃! j, j ≠ k ∧ w j = w k) ↔ (List.ofFn w).count (w k) = 2 := fun k => by
    have hk : k ∈ Finset.univ.filter fun j => w j = w k := by simp
    rw [count_ofFn_eq_card, ← Finset.card_erase_add_one hk, Nat.succ_inj (b := 1),
      Finset.card_eq_one, Finset.singleton_iff_unique_mem]
    simp
  simp only [IsChordWord, IsDoubleOccurrence, List.forall_mem_ofFn_iff, key]

end Published2.Links.ChordDiagram
