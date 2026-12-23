import Canon.Lemmas.Garside.PermBraid

/-!
# Runs are reduced words

A list of letters in strictly increasing order, and one in strictly decreasing order, is a reduced
word; so the lift of its permutation is the product of its letters.  The permutation of the run
`0, …, L - 1` read backwards is a cycle (`Garside.Perm.wordPerm_initialRun_reverse_val`).
-/

namespace Garside.Perm

open Equiv

variable {m : ℕ}

/-- The permutation of a word fixes the points beyond its letters. -/
theorem wordPerm_apply_of_forall_lt {w : List (Fin m)} {a : Fin (m + 1)}
    (h : ∀ j ∈ w, (j : ℕ) + 1 < a) : wordPerm w a = a := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun l hl => h l (by simp [hl])]
    have := h j (by simp)
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp only [ne_eq, Fin.ext_iff] <;>
      simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Behind letters below `i`, the points `i` and `i + 1` are in order. -/
theorem wordPerm_castSucc_lt_succ {w : List (Fin m)} {i : Fin m} (h : ∀ j ∈ w, (j : ℕ) < i) :
    wordPerm w i.castSucc < wordPerm w i.succ := by
  have h1 : ∀ a : Fin (m + 1), (i : ℕ) < a → wordPerm w a = a := fun a ha =>
    wordPerm_apply_of_forall_lt fun j hj => by have := h j hj; omega
  have h2 : wordPerm w i.succ = i.succ := h1 _ (by simp)
  rw [h2]
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.1 hc) with e | e
  · exact absurd ((wordPerm w).injective (h2.trans e)) i.castSucc_lt_succ.ne'
  · have e2 := h1 _ ((Nat.lt_succ_self (i : ℕ)).trans e)
    have := congrArg Fin.val ((wordPerm w).injective e2)
    simp only [Fin.lt_def, Fin.val_succ] at e
    simp only [Fin.val_castSucc] at this
    omega

/-- An increasing list of letters is a reduced word. -/
theorem isReduced_of_increasing (w : List (Fin m)) (h : w.Pairwise (· < ·)) : IsReduced w := by
  induction w using List.reverseRecOn with
  | nil => exact isReduced_nil
  | append_singleton w i ih =>
    rw [List.pairwise_append] at h
    rw [IsReduced, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one,
      invCount_mul_adjSwap_of_lt (wordPerm_castSucc_lt_succ fun j hj => h.2.2 j hj i (by simp)),
      ih h.1, List.length_append, List.length_singleton]

/-- A decreasing list of letters is a reduced word. -/
theorem isReduced_of_decreasing (w : List (Fin m)) (h : w.Pairwise (· > ·)) : IsReduced w := by
  induction w with
  | nil => exact isReduced_nil
  | cons i w ih =>
    rw [List.pairwise_cons] at h
    rw [IsReduced, wordPerm_cons, invCount_adjSwap_mul_of_lt, ih h.2, List.length_cons]
    rw [← wordPerm_reverse]
    exact wordPerm_castSucc_lt_succ fun j hj => h.1 j (List.mem_reverse.1 hj)

/-- The letters `0, …, L - 1` among `M` letters. -/
def initialRun {L M : ℕ} (h : L ≤ M) : List (Fin M) := (List.finRange L).map (Fin.castLE h)

/-- An initial run is increasing. -/
theorem pairwise_initialRun {L M : ℕ} (h : L ≤ M) : (initialRun h).Pairwise (· < ·) :=
  List.pairwise_map.2 ((List.pairwise_lt_finRange L).imp fun hab => hab)

/-- An initial run is followed by its next letter. -/
theorem initialRun_succ {L M : ℕ} (h : L + 1 ≤ M) :
    initialRun h = initialRun (Nat.le_of_succ_le h) ++ [⟨L, h⟩] := by
  rw [initialRun, List.finRange_succ_last, List.map_append, List.map_map]
  exact congrArg₂ _ rfl rfl

/-- The permutation of an initial run read backwards carries `0` to the end of the run and lowers
the points behind it. -/
theorem wordPerm_initialRun_reverse_val :
    ∀ {L M : ℕ} (h : L ≤ M) (x : Fin (M + 1)), ((wordPerm (initialRun h).reverse) x : ℕ) =
      if (x : ℕ) = 0 then L else if (x : ℕ) ≤ L then (x : ℕ) - 1 else x := by
  intro L
  induction L with
  | zero =>
    intro M h x
    rw [initialRun, List.finRange_zero, List.map_nil, List.reverse_nil, wordPerm_nil]
    simp only [Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  | succ L ih =>
    intro M h x
    have e := ih (Nat.le_of_succ_le h) x
    rw [initialRun_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      wordPerm_cons, Equiv.Perm.mul_apply]
    generalize wordPerm (initialRun (Nat.le_of_succ_le h)).reverse x = y at e ⊢
    have hx := x.isLt
    rw [adjSwap, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs at e ⊢ <;> (try simp only [Fin.val_succ, Fin.val_castSucc] at *) <;> omega

end Garside.Perm
