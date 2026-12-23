import Canon.Lemmas.JonesCounting.AltWord

/-!
# The alternating braid word of a word of numbers

A word of numbers below `N` whose strands come back to their positions is the word of numbers
of a braid word; its alternating word `JonesCounting.altWord (j + 1)` has the letters of
`JonesCounting.altWordNat (j + 1)`, the signs of the parities of the indices, and its strands
come back to their positions.
-/

namespace JonesCounting

open JonesApproximation

/-- **The alternating braid word of a word of numbers.** Let `W` be a word with letters written
as numbers below `N`, whose strands come back to their positions. For every `j` there is a braid
word with generators indexed by `Fin N` whose letters, written as numbers, are those of the
alternating word `altWordNat (j + 1) W`, whose strands come back to their positions, and whose
letters have the sign of the parity of their index. -/
theorem exists_natWord_eq_altWordNat {N : ℕ} {W : List (ℕ × Bool)} (hW : ∀ a ∈ W, a.1 < N)
    (hpure : Braid.platPerm (W.map Prod.fst) = 1) (j : ℕ) :
    ∃ w : List (Fin N × Bool), natWord w = altWordNat (j + 1) W ∧
      Braid.platPerm (w.map fun x => x.1.val) = 1 ∧
      ∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0) := by
  obtain ⟨W₀, hW₀⟩ := exists_natWord_eq W hW
  have hmap : (W₀.map fun x => x.1.val) = W.map Prod.fst := by
    rw [← hW₀]
    unfold natWord
    rw [List.map_map]
    rfl
  exact ⟨altWord (j + 1) W₀, by rw [natWord_altWord, hW₀],
    (platPerm_altWord (Nat.succ_pos j) W₀).trans (by rw [hmap, hpure]),
    snd_eq_of_mem_altWord (j + 1) W₀⟩

end JonesCounting
