/-
The plat word of a braid word.
-/
import Canon.Lemmas.Braid.StrandLayer

/-!
# The plat word of a braid word

A closed braid on `N` strands is brought into plat position by doubling its strands: the strand
`k` becomes the pair of the places `2 * k` (ascending) and `2 * k + 1` (descending) among
`2 * N` places.  A letter `(m, b)` of the braid word, a half turn of the strands `m` and
`m + 1`, becomes three letters on the `2 * N` places: the descending strand of the pair `m`
passes the ascending strand of the pair `m + 1`, the two ascending strands make the half turn
of the letter, and the descending strand comes back.  The descending strands end where they
started, and the ascending strands are permuted as the strands of the braid word are.

## Main definitions

* `Kontsevich.Plat.platLetter`: the three letters of a letter of a braid word.
* `Kontsevich.Plat.platWord`: the plat word of a braid word.

## Main results

* `Kontsevich.Plat.strandPerm_platWord_even`, `Kontsevich.Plat.strandPerm_platWord_odd`: the
  permutation of the strands of the plat word on the even and on the odd places.
* `Kontsevich.Plat.toPerm_platWord_even`, `Kontsevich.Plat.toPerm_platWord_odd`,
  `Kontsevich.Plat.toPerm_platWord_mod_two`: the permutation of the braid of the plat word; it
  keeps the parity of the places.
-/

namespace Kontsevich.Plat

open Braid

variable {N : ℕ}

/-- The three letters on `2 * N` places of a letter `(m, b)` of a braid word on `N` strands:
a positive half turn of the places `2 * m + 1` and `2 * m + 2`, the half turn `b` of the places
`2 * m` and `2 * m + 1`, and a negative half turn of the places `2 * m + 1` and `2 * m + 2`. -/
def platLetter (a : Fin (N - 1) × Bool) : List (Fin (2 * N - 1) × Bool) :=
  [(⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, true),
    (⟨2 * a.1.val, by have := a.1.isLt; omega⟩, a.2),
    (⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, false)]

/-- The plat word of a braid word on `N` strands: the word on `2 * N` places in which every
letter is replaced by its three letters. -/
def platWord (w : List (Fin (N - 1) × Bool)) : List (Fin (2 * N - 1) × Bool) :=
  w.flatMap platLetter

/-- The plat word of the empty word is empty. -/
@[simp]
theorem platWord_nil : platWord ([] : List (Fin (N - 1) × Bool)) = [] :=
  rfl

/-- The plat word of a word begins with the three letters of its first letter. -/
@[simp]
theorem platWord_cons (a : Fin (N - 1) × Bool) (w : List (Fin (N - 1) × Bool)) :
    platWord (a :: w) = platLetter a ++ platWord w :=
  rfl

/-- The plat word has three letters for each letter of the word. -/
@[simp]
theorem length_platWord (w : List (Fin (N - 1) × Bool)) :
    (platWord w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [platWord_cons, List.length_append, ih, List.length_cons]
    simp only [platLetter, List.length_cons, List.length_nil]
    omega

/-- The permutation of the strands of the three letters of a letter `(m, b)`: it exchanges the
places `2 * m` and `2 * m + 2` and fixes every other place. -/
theorem strandPerm_platLetter_val (a : Fin (N - 1) × Bool) (j : Fin (2 * N)) :
    (strandPerm (platLetter a) j).val =
      if j.val = 2 * a.1.val then 2 * a.1.val + 2
      else if j.val = 2 * a.1.val + 2 then 2 * a.1.val else j.val := by
  have h : strandPerm (platLetter a) j =
      BraidGroup.adjSwap (2 * N) ⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩
        (BraidGroup.adjSwap (2 * N) ⟨2 * a.1.val, by have := a.1.isLt; omega⟩
          (BraidGroup.adjSwap (2 * N) ⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩ j)) := by
    simp [platLetter, strandPerm_cons, Equiv.Perm.mul_apply]
  rw [h]
  simp only [adjSwap_val]
  split_ifs <;> omega

/-- The three letters of a letter move the ascending strand of the pair `k` to the pair to
which the letter moves the strand `k`. -/
theorem strandPerm_platLetter_even (a : Fin (N - 1) × Bool) (k : Fin N) {j : Fin (2 * N)}
    (hj : j.val = 2 * k.val) :
    (strandPerm (platLetter a) j).val = 2 * (BraidGroup.adjSwap N a.1 k).val := by
  rw [strandPerm_platLetter_val, adjSwap_val]
  split_ifs <;> omega

/-- The three letters of a letter fix the odd places. -/
theorem strandPerm_platLetter_odd (a : Fin (N - 1) × Bool) {j : Fin (2 * N)}
    (hj : j.val % 2 = 1) : strandPerm (platLetter a) j = j := by
  apply Fin.ext
  rw [strandPerm_platLetter_val]
  split_ifs <;> omega

/-- The plat word permutes the ascending strands as the word permutes its strands: the strand
that starts at the place `2 * k` ends at the place `2 * k'`, where `k'` is the end of the strand
of the word that starts at `k`. -/
theorem strandPerm_platWord_even (w : List (Fin (N - 1) × Bool)) (k : Fin N) {j : Fin (2 * N)}
    (hj : j.val = 2 * k.val) : (strandPerm (platWord w) j).val = 2 * (strandPerm w k).val := by
  induction w generalizing k j with
  | nil => simpa using hj
  | cons a w ih =>
    rw [platWord_cons, strandPerm_append, Equiv.Perm.mul_apply, strandPerm_cons,
      Equiv.Perm.mul_apply]
    exact ih _ (strandPerm_platLetter_even a k hj)

/-- The descending strands of the plat word end where they start: the plat word fixes the odd
places. -/
theorem strandPerm_platWord_odd (w : List (Fin (N - 1) × Bool)) {j : Fin (2 * N)}
    (hj : j.val % 2 = 1) : strandPerm (platWord w) j = j := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [platWord_cons, strandPerm_append, Equiv.Perm.mul_apply, strandPerm_platLetter_odd a hj,
      ih]

/-- The permutation of the braid of the plat word sends the place `2 * k` to the place
`2 * k'`, where `k'` is the image of `k` under the permutation of the braid of the word. -/
theorem toPerm_platWord_even (w : List (Fin (N - 1) × Bool)) (k : Fin N) {j : Fin (2 * N)}
    (hj : j.val = 2 * k.val) :
    (BraidGroup.toPerm (2 * N) (BraidGroup.mk (2 * N) (FreeGroup.mk (platWord w))) j).val =
      2 * (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk w)) k).val := by
  set k' := BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk w)) k with hk'
  have h1 : strandPerm w k' = k := by
    rw [strandPerm_eq_toPerm_inv, hk', Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have h2 : strandPerm (platWord w) ⟨2 * k'.val, by omega⟩ = j := by
    apply Fin.ext
    rw [strandPerm_platWord_even w k' rfl, h1, hj]
  rw [← h2, strandPerm_eq_toPerm_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The permutation of the braid of the plat word fixes the odd places. -/
theorem toPerm_platWord_odd (w : List (Fin (N - 1) × Bool)) {j : Fin (2 * N)}
    (hj : j.val % 2 = 1) :
    BraidGroup.toPerm (2 * N) (BraidGroup.mk (2 * N) (FreeGroup.mk (platWord w))) j = j := by
  have h := strandPerm_platWord_odd w hj
  rw [strandPerm_eq_toPerm_inv, Equiv.Perm.inv_eq_iff_eq] at h
  exact h.symm

/-- The permutation of the braid of the plat word keeps the parity of the places. -/
theorem toPerm_platWord_mod_two (w : List (Fin (N - 1) × Bool)) (j : Fin (2 * N)) :
    (BraidGroup.toPerm (2 * N) (BraidGroup.mk (2 * N) (FreeGroup.mk (platWord w))) j).val % 2 =
      j.val % 2 := by
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · have hk : j.val / 2 < N := by have := j.isLt; omega
    rw [toPerm_platWord_even w ⟨j.val / 2, hk⟩ (by simp only; omega), h]
    omega
  · rw [toPerm_platWord_odd w h]

end Kontsevich.Plat
