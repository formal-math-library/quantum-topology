/-
The rows met by the vertical lines of a blown grid.
-/
import Canon.Lemmas.Grid.BraidWordCount
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.Weight.BlownGrid

/-!
# The rows met in a blown grid

A companion grid is given by the orders of its columns and rows with its last column first, the
column `0` next and its last row lowest.  In the blown grid with the shift by one and the last
strand in the single lines, a vertical line meets in each block the rows that are read off from
the companion, at the start of a block of columns, and change by one strand at a time inside it.

## Main definitions

* `Grid.Diagram.rowsBelow`: the rows met by a line below a height.
* `Grid.IsBlownPair`: a companion and its blown grid in this position.

## Main results

* `Grid.IsBlownPair.rowsBelow_start`, `Grid.IsBlownPair.rowsBelow_single`,
  `Grid.IsBlownPair.rowsBelow_block`, `Grid.IsBlownPair.rowsBelow_corner`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

namespace Diagram

variable {N : ℕ}

/-- The number of rows below the height `y` that are met before the column `c`. -/
def rowsBelow (G : Diagram N) (c y : ℕ) : ℤ :=
  ((G.rowsBefore c).filter fun j : Fin N => (j : ℕ) < y).card

/-- Below a row they are the rows counted by `rankBefore`. -/
theorem rowsBelow_val (G : Diagram N) (c : ℕ) (j : Fin N) :
    G.rowsBelow c j = G.rankBefore c j := rfl

/-- Below the height zero there is no row. -/
theorem rowsBelow_zero (G : Diagram N) (c : ℕ) : G.rowsBelow c 0 = 0 := by
  simp [rowsBelow]

/-- Below the top all rows are counted. -/
theorem rowsBelow_top (G : Diagram N) {c : ℕ} (hc : c ≤ N) :
    G.rowsBelow c N = G.braidStrands := by
  rw [rowsBelow, Finset.filter_true_of_mem fun j _ => j.isLt, G.card_rowsBefore hc]

/-- The count as a sum over all rows. -/
theorem rowsBelow_eq_sum (G : Diagram N) (c y : ℕ) :
    G.rowsBelow c y =
      ∑ j : Fin N, if j ∈ G.rowsBefore c ∧ (j : ℕ) < y then (1 : ℤ) else 0 := by
  rw [rowsBelow, Finset.sum_boole]
  congr 2
  ext j
  simp

/-- One row higher. -/
theorem rowsBelow_succ_height (G : Diagram N) (c : ℕ) (j : Fin N) :
    G.rowsBelow c (j + 1) = G.rowsBelow c j + if j ∈ G.rowsBefore c then 1 else 0 := by
  rw [rowsBelow_eq_sum, rowsBelow_eq_sum,
    ← Finset.sum_ite_eq' univ j (fun j' => if j' ∈ G.rowsBefore c then (1 : ℤ) else 0) |>.trans
      (if_pos (mem_univ j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  by_cases hj : j' = j
  · subst hj
    simp
  · have := Fin.val_ne_of_ne hj
    simp only [hj, if_false, add_zero]
    exact if_congr (and_congr_right fun _ => by omega) rfl rfl

/-- **Across a column** the row of the `X` leaves and the row of the `O` enters. -/
theorem rowsBelow_succ (G : Diagram N) (i : Fin N) (y : ℕ) :
    G.rowsBelow (i + 1) y = G.rowsBelow i y + (if (G.O i : ℕ) < y then 1 else 0) -
      if (G.X i : ℕ) < y then 1 else 0 := by
  rw [rowsBelow_eq_sum, rowsBelow_eq_sum,
    ← Finset.sum_ite_eq' univ (G.O i) (fun j => if (j : ℕ) < y then (1 : ℤ) else 0) |>.trans
      (if_pos (mem_univ _)),
    ← Finset.sum_ite_eq' univ (G.X i) (fun j => if (j : ℕ) < y then (1 : ℤ) else 0) |>.trans
      (if_pos (mem_univ _)),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hX : G.X i ∈ G.rowsBefore i := G.X_mem_rowsBefore i
  have hO : G.O i ∉ G.rowsBefore i := G.O_notMem_rowsBefore i
  simp only [G.rowsBefore_succ, mem_insert, mem_erase]
  by_cases h1 : j = G.O i
  · subst h1
    simp [hO, G.O_ne_X i]
  · by_cases h2 : j = G.X i
    · subst h2
      simp [hX, h1]
    · simp [h1, h2]

/-- Membership across a column. -/
theorem mem_rowsBefore_succ_indicator (G : Diagram N) (i : Fin N) (j : Fin N) :
    (if j ∈ G.rowsBefore (i + 1) then (1 : ℤ) else 0) =
      (if j ∈ G.rowsBefore i then 1 else 0) + (if j = G.O i then 1 else 0) -
        if j = G.X i then 1 else 0 := by
  have hX : G.X i ∈ G.rowsBefore i := G.X_mem_rowsBefore i
  have hO : G.O i ∉ G.rowsBefore i := G.O_notMem_rowsBefore i
  simp only [G.rowsBefore_succ, mem_insert, mem_erase]
  by_cases h1 : j = G.O i
  · subst h1
    simp [hO, G.O_ne_X i]
  · by_cases h2 : j = G.X i
    · subst h2
      simp [hX, h1]
    · simp [h1, h2]

end Diagram

/-- A companion `J` and its blown grid `G`, in normal position: the last column of the companion
comes first and the column `0` next, the last row is lowest and the last but one is below the row
`0`; the strands are shifted by one and the last one takes the single lines. -/
structure IsBlownPair {n L : ℕ} (cp rp : Equiv.Perm (Fin (L + 1))) (G : Diagram (n * L + 1))
    (J : Diagram (L + 1)) : Prop where
  two_le_n : 2 ≤ n
  two_le_L : 2 ≤ L
  cp_last : cp (Fin.last L) = 0
  cp_zero : (cp 0 : ℕ) = 1
  rp_last : rp (Fin.last L) = 0
  corner : rp (Fin.last L - 1) < rp 0
  J_O : ∀ i, J.O (cp i) = rp (i - 1)
  J_X : ∀ i, J.X (cp i) = rp i
  G_O : ∀ k i, G.O (colAt cp k i) = rowAt rp k (i - 1)
  G_X : ∀ k i, G.X (colAt cp k i) = if i = 0 then rowAt rp ⟨0, by omega⟩ 0
    else if i = Fin.last L ∧ (k : ℕ) + 1 ≠ n then rowAt rp (finRotate n k) 0 else rowAt rp k i

namespace IsBlownPair

variable {n L : ℕ} {cp rp : Equiv.Perm (Fin (L + 1))} {G : Diagram (n * L + 1)}
  {J : Diagram (L + 1)}

/-- The height of the row `j` of the block of the companion row `i`. -/
def height (n : ℕ) (rp : Equiv.Perm (Fin (L + 1))) (i : Fin (L + 1)) (j : ℕ) : ℕ :=
  1 + n * ((rp i : ℕ) - 1) + j

/-- The companion row is met before its line `q`, as a number. -/
def met (J : Diagram (L + 1)) (q : ℕ) (r : Fin (L + 1)) : ℤ :=
  if r ∈ J.rowsBefore q then 1 else 0

variable (h : IsBlownPair cp rp G J)
include h

theorem last_ne_zero : (Fin.last L : Fin (L + 1)) ≠ 0 := fun e => by
  have := congrArg Fin.val e
  simp at this
  have := h.two_le_L
  omega

theorem one_le_rp {i : Fin (L + 1)} (hi : i ≠ Fin.last L) : 1 ≤ (rp i : ℕ) := by
  rw [Nat.one_le_iff_ne_zero, ← Fin.val_zero (L + 1), ← h.rp_last]
  exact fun e => hi (rp.injective (Fin.ext e))

theorem two_le_cp {i : Fin (L + 1)} (h0 : i ≠ 0) (hi : i ≠ Fin.last L) : 2 ≤ (cp i : ℕ) := by
  have h1 : (cp i : ℕ) ≠ 1 := fun e => h0 (cp.injective (Fin.ext (e.trans h.cp_zero.symm)))
  have h2 : (cp i : ℕ) ≠ 0 := fun e =>
    hi (cp.injective (Fin.ext (by rw [e, h.cp_last]; rfl)))
  omega

/-- The shift of a strand but the last. -/
theorem val_finRotate {k : Fin n} (hk : (k : ℕ) + 1 < n) : (finRotate n k : ℕ) = k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by rw [Fin.val_last]; omega))

/-- The value of a row. -/
theorem val_rowAt (k : Fin n) (i : Fin (L + 1)) :
    (rowAt rp k i : ℕ) = if i = Fin.last L then 0 else height n rp i k := by
  rw [rowAt, val_blowPos, h.rp_last]
  by_cases hi : i = Fin.last L
  · subst hi
    simp [h.rp_last]
  · have h1 := h.one_le_rp hi
    have h2 : n * ((rp i : ℕ) - 1) + n = n * (rp i : ℕ) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    rw [if_neg hi, if_neg hi, if_pos (Fin.lt_def.2 (by rw [Fin.val_zero]; omega))]
    have := k.isLt
    unfold height
    omega

/-- The value of the column of the corner. -/
theorem val_colAt_last (k : Fin n) : (colAt cp k (Fin.last L) : ℕ) = k := by
  rw [colAt, val_blowPos, h.cp_last, if_neg h.last_ne_zero, if_neg (Fin.not_lt_zero _)]
  simp

/-- The value of the single column. -/
theorem val_colAt_zero (k : Fin n) : (colAt cp k 0 : ℕ) = n := by
  rw [colAt, val_blowPos, h.cp_zero]
  simp

/-- The value of the other columns. -/
theorem val_colAt (k : Fin n) {i : Fin (L + 1)} (h0 : i ≠ 0) (hi : i ≠ Fin.last L) :
    (colAt cp k i : ℕ) = 1 + n * ((cp i : ℕ) - 1) + k := by
  have h1 := h.two_le_cp h0 hi
  rw [colAt, val_blowPos, if_neg h0, if_pos (Fin.lt_def.2 (by rw [h.cp_zero]; omega))]
  have h2 : n * ((cp i : ℕ) - 1) + n = n * (cp i : ℕ) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have := k.isLt
  omega

/-- Whether a row lies below a height. -/
theorem rowAt_lt_height {i : Fin (L + 1)} (hi : i ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) (k : Fin n)
    (i' : Fin (L + 1)) : (if (rowAt rp k i' : ℕ) < height n rp i j then (1 : ℤ) else 0) =
      (if rp i' < rp i then 1 else 0) + if i' = i then (if (k : ℕ) < j then 1 else 0) else 0 := by
  rw [h.val_rowAt]
  by_cases hl : i' = Fin.last L
  · subst hl
    rw [if_pos rfl, if_pos (by unfold height; omega), h.rp_last,
      if_pos (Fin.lt_def.2 (by rw [Fin.val_zero]; exact h.one_le_rp hi)),
      if_neg (fun e => hi e.symm), add_zero]
  rw [if_neg hl]
  have h1 := h.one_le_rp hl
  have h1' := h.one_le_rp hi
  rcases lt_trichotomy (rp i' : ℕ) (rp i) with hlt | heq | hgt
  · have : n * ((rp i' : ℕ) - 1) + n ≤ n * ((rp i : ℕ) - 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left n (by omega)
    have := k.isLt
    rw [if_pos (by unfold height; omega), if_pos (Fin.lt_def.2 hlt),
      if_neg (fun e => by rw [e] at hlt; omega), add_zero]
  · obtain rfl : i' = i := rp.injective (Fin.ext heq)
    rw [if_neg (lt_irrefl (rp i')), zero_add, if_pos rfl]
    refine if_congr ?_ rfl rfl
    unfold height
    omega
  · have : n * ((rp i : ℕ) - 1) + n ≤ n * ((rp i' : ℕ) - 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left n (by omega)
    rw [if_neg (by unfold height; omega), if_neg (fun e => by rw [Fin.lt_def] at e; omega),
      if_neg (fun e => by rw [e] at hgt; omega), add_zero]

/-- **Before the first column** a row is met if the companion row is. -/
theorem mem_rowsBefore_zero (k : Fin n) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) :
    rowAt rp k i ∈ G.rowsBefore 0 ↔ rp i ∈ J.rowsBefore 0 := by
  have hL := h.two_le_L
  simp only [Diagram.mem_rowsBefore, Nat.not_lt_zero, false_or, zero_le, or_true,
    and_true]
  have hi1 : i + 1 ≠ 0 := fun e => hi ((eq_sub_of_add_eq e).trans (by ext; simp))
  have hGO : G.O.symm (rowAt rp k i) = colAt cp k (i + 1) := by
    rw [Equiv.symm_apply_eq, h.G_O, add_sub_cancel_right]
  have hJO : J.O.symm (rp i) = cp (i + 1) := by
    rw [Equiv.symm_apply_eq, h.J_O, add_sub_cancel_right]
  have hJX : J.X.symm (rp i) = cp i := by rw [Equiv.symm_apply_eq, h.J_X]
  rw [hGO, hJO, hJX]
  by_cases h0 : i = 0
  · subst h0
    rw [zero_add]
    have h1 : (1 : Fin (L + 1)) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have h1' : (1 : Fin (L + 1)) ≠ Fin.last L := fun e => by
      have := congrArg Fin.val e
      rw [Fin.val_one', Fin.val_last, Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine iff_of_true ?_ (by rw [h.cp_zero]; exact h.two_le_cp h1 h1')
    rw [h.val_colAt _ h1 h1']
    have h2 := h.two_le_cp h1 h1'
    have h3 : n * 1 ≤ n * ((cp 1 : ℕ) - 1) := Nat.mul_le_mul_left n (by omega)
    by_cases hk : (k : ℕ) = 0
    · have hGX : G.X.symm (rowAt rp k 0) = colAt cp k 0 := by
        rw [Equiv.symm_apply_eq, h.G_X, if_pos rfl]
        exact congrArg (rowAt rp · 0) (Fin.ext hk)
      rw [hGX, h.val_colAt_zero]
      omega
    · set k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩
      have hk' : (k' : ℕ) + 1 = k := by simp [k']; omega
      have hGX : G.X.symm (rowAt rp k 0) = colAt cp k' (Fin.last L) := by
        rw [Equiv.symm_apply_eq, h.G_X, if_neg h.last_ne_zero,
          if_pos ⟨rfl, by omega⟩]
        refine congrArg (rowAt rp · 0) (Fin.ext ?_)
        rw [h.val_finRotate (by omega)]
        omega
      rw [hGX, h.val_colAt_last]
      omega
  · have hGX : G.X.symm (rowAt rp k i) = colAt cp k i := by
      rw [Equiv.symm_apply_eq, h.G_X, if_neg h0, if_neg (fun e => hi e.1)]
    rw [hGX, ← Fin.lt_def, ← Fin.lt_def, colAt, colAt, blowPos_lt_iff]
    exact ⟨fun e => e.elim id fun e' => absurd e'.1 fun e'' => by
      have := congrArg Fin.val e''
      rw [Fin.val_add_one] at this
      split_ifs at this <;> omega, Or.inl⟩

/-- The single row is met before the first column. -/
theorem zero_mem_rowsBefore_zero : (0 : Fin (n * L + 1)) ∈ G.rowsBefore 0 ∧
    (0 : Fin (L + 1)) ∈ J.rowsBefore 0 := by
  have hn := h.two_le_n
  simp only [Diagram.mem_rowsBefore, Nat.not_lt_zero, false_or, zero_le, or_true,
    and_true]
  set k : Fin n := ⟨n - 1, by omega⟩
  have hr : rowAt rp k (Fin.last L) = 0 := Fin.ext (by rw [h.val_rowAt, if_pos rfl]; rfl)
  have hGO : G.O.symm 0 = colAt cp k 0 := by
    rw [Equiv.symm_apply_eq, h.G_O, show (0 : Fin (L + 1)) - 1 = Fin.last L by ext; simp, hr]
  have hGX : G.X.symm 0 = colAt cp k (Fin.last L) := by
    rw [Equiv.symm_apply_eq, h.G_X, if_neg h.last_ne_zero,
      if_neg (fun e => e.2 (by simp [k]; omega)), hr]
  have hJO : J.O.symm 0 = cp 0 := by
    rw [Equiv.symm_apply_eq, h.J_O, show (0 : Fin (L + 1)) - 1 = Fin.last L by ext; simp,
      h.rp_last]
  have hJX : J.X.symm 0 = cp (Fin.last L) := by rw [Equiv.symm_apply_eq, h.J_X, h.rp_last]
  rw [hGO, hGX, hJO, hJX, h.val_colAt_zero, h.val_colAt_last, h.cp_zero, h.cp_last]
  exact ⟨by simp [k]; omega, by simp⟩

/-- **Before the first column** the rows met are `n` times those of the companion, the single one
counting once. -/
theorem rowsBelow_first {i : Fin (L + 1)} (hi : i ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) :
    G.rowsBelow 0 (height n rp i j) =
      1 + n * (J.rowsBelow 0 (rp i) - 1) + met J 0 (rp i) * j := by
  have key : ∀ r : ℕ, ∀ i : Fin (L + 1), (rp i : ℕ) = r → i ≠ Fin.last L →
      ∀ j ≤ n, G.rowsBelow 0 (height n rp i j) =
        1 + n * (J.rowsBelow 0 (rp i) - 1) + met J 0 (rp i) * j := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro i hr hi j hj
      induction j with
      | zero =>
        by_cases h1 : (rp i : ℕ) = 1
        · rw [show height n rp i 0 = ((0 : Fin (n * L + 1)) : ℕ) + 1 by
              simp [height, h1], Diagram.rowsBelow_succ_height,
            show (rp i : ℕ) = ((0 : Fin (L + 1)) : ℕ) + 1 by simp [h1],
            Diagram.rowsBelow_succ_height, if_pos h.zero_mem_rowsBefore_zero.1,
            if_pos h.zero_mem_rowsBefore_zero.2]
          simp [Diagram.rowsBelow_zero]
        · have h1' := h.one_le_rp hi
          set i' := rp.symm ⟨(rp i : ℕ) - 1, by omega⟩
          have hv : (rp i' : ℕ) + 1 = rp i := by simp [i']; omega
          have hi' : i' ≠ Fin.last L := fun e => by
            rw [e, h.rp_last, Fin.val_zero] at hv
            omega
          have hh : height n rp i 0 = height n rp i' n := by
            have : n * ((rp i' : ℕ) - 1) + n = n * ((rp i : ℕ) - 1) := by
              rw [← Nat.mul_succ]
              congr 1
              have := h.one_le_rp hi'
              omega
            unfold height
            omega
          rw [hh, ih _ (by omega) i' rfl hi' n le_rfl, ← hv,
            Diagram.rowsBelow_succ_height, met]
          push_cast
          ring
      | succ j ihj =>
        set k : Fin n := ⟨j, by omega⟩
        have hk : height n rp i (j + 1) = (rowAt rp k i : ℕ) + 1 := by
          rw [h.val_rowAt, if_neg hi]
          simp [height, k]
          omega
        rw [hk, Diagram.rowsBelow_succ_height,
          show (rowAt rp k i : ℕ) = height n rp i j by rw [h.val_rowAt, if_neg hi],
          ihj (by omega)]
        simp only [h.mem_rowsBefore_zero k hi, met]
        push_cast
        ring
  exact key _ i rfl hi j hj

/-- Inside the first block of columns. -/
theorem rowsBelow_corner {i : Fin (L + 1)} (hi : i ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) {a : ℕ}
    (ha : a ≤ n) : G.rowsBelow a (height n rp i j) = G.rowsBelow 0 (height n rp i j) +
      a * (if rp (Fin.last L - 1) < rp i then 1 else 0) +
      (if Fin.last L - 1 = i then ((min j a : ℕ) : ℤ) else 0) -
      ((min a (n - 1) : ℕ) : ℤ) * (if rp 0 < rp i then 1 else 0) -
      (if 0 = i then ((min (min a (n - 1)) (j - 1) : ℕ) : ℤ) else 0) -
      if a = n then 1 else 0 := by
  have hn := h.two_le_n
  induction a with
  | zero => simp [show ¬ (0 : ℕ) = n by omega]
  | succ a ih =>
    set k : Fin n := ⟨a, by omega⟩
    have hk : (colAt cp k (Fin.last L) : ℕ) = a := h.val_colAt_last k
    conv_lhs => rw [← hk]
    rw [Diagram.rowsBelow_succ, hk, ih (by omega), h.G_O, h.rowAt_lt_height hi hj]
    by_cases hlast : a + 1 = n
    · have hX : G.X (colAt cp k (Fin.last L)) = rowAt rp k (Fin.last L) := by
        rw [h.G_X, if_neg h.last_ne_zero, if_neg fun e => e.2 hlast]
      have h1 : (if rp (Fin.last L) < rp i then (1 : ℤ) else 0) = 1 :=
        if_pos (Fin.lt_def.2 (by rw [h.rp_last, Fin.val_zero]; exact h.one_le_rp hi))
      rw [hX, h.rowAt_lt_height hi hj, h1, if_neg (Ne.symm hi), if_pos hlast,
        if_neg (show ¬ a = n by omega), show min (a + 1) (n - 1) = a by omega,
        show min a (n - 1) = a by omega]
      simp only [k]
      push_cast
      split_ifs <;> omega
    · have hX : G.X (colAt cp k (Fin.last L)) = rowAt rp (finRotate n k) 0 := by
        rw [h.G_X, if_neg h.last_ne_zero, if_pos ⟨rfl, hlast⟩]
      rw [hX, h.rowAt_lt_height hi hj, val_finRotate h (k := k) (by simp [k]; omega),
        if_neg hlast, if_neg (show ¬ a = n by omega), show min (a + 1) (n - 1) = a + 1 by omega,
        show min a (n - 1) = a by omega]
      simp only [k]
      push_cast
      split_ifs <;> omega

/-- Inside another block of columns. -/
theorem rowsBelow_block {i c : Fin (L + 1)} (hi : i ≠ Fin.last L) (h0 : c ≠ 0)
    (hc : c ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) {a : ℕ} (ha : a ≤ n) :
    G.rowsBelow (1 + n * ((cp c : ℕ) - 1) + a) (height n rp i j) =
      G.rowsBelow (1 + n * ((cp c : ℕ) - 1)) (height n rp i j) +
        a * ((if rp (c - 1) < rp i then 1 else 0) - if rp c < rp i then 1 else 0) +
        ((if c - 1 = i then ((min j a : ℕ) : ℤ) else 0) -
          if c = i then ((min j a : ℕ) : ℤ) else 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    set k : Fin n := ⟨a, by omega⟩
    have hk : (colAt cp k c : ℕ) = 1 + n * ((cp c : ℕ) - 1) + a := h.val_colAt k h0 hc
    have hX : G.X (colAt cp k c) = rowAt rp k c := by
      rw [h.G_X, if_neg h0, if_neg fun e => hc e.1]
    rw [← add_assoc, ← hk, Diagram.rowsBelow_succ, hk, ih (by omega), h.G_O, hX,
      h.rowAt_lt_height hi hj, h.rowAt_lt_height hi hj]
    simp only [k]
    push_cast
    split_ifs <;> omega

/-- Across a companion column. -/
theorem companion_succ {q : ℕ} {c : Fin (L + 1)} (hq : (cp c : ℕ) = q) (i : Fin (L + 1)) :
    J.rowsBelow (q + 1) (rp i) = J.rowsBelow q (rp i) + (if rp (c - 1) < rp i then 1 else 0) -
        (if rp c < rp i then 1 else 0) ∧
      met J (q + 1) (rp i) = met J q (rp i) + (if c - 1 = i then 1 else 0) -
        if c = i then 1 else 0 := by
  subst hq
  constructor
  · rw [Diagram.rowsBelow_succ, h.J_O, h.J_X]
    simp only [Fin.lt_def]
  · simp only [met, Diagram.mem_rowsBefore_succ_indicator, h.J_O, h.J_X,
      rp.injective.eq_iff, @eq_comm _ i]

/-- **The first lines of the blocks**, and the last line of all. -/
theorem rowsBelow_start {i : Fin (L + 1)} (hi : i ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) {q : ℕ}
    (hq : 2 ≤ q) (hqL : q ≤ L + 1) : G.rowsBelow (1 + n * (q - 1)) (height n rp i j) =
      1 + n * (J.rowsBelow q (rp i) - 1) + met J q (rp i) * j := by
  have hn := h.two_le_n
  induction q, hq using Nat.le_induction with
  | base =>
    set k : Fin n := ⟨0, by omega⟩
    have hk : (colAt cp k 0 : ℕ) = n := h.val_colAt_zero k
    have hz : (0 : Fin (L + 1)) - 1 = Fin.last L := by ext; simp
    obtain ⟨e1, e2⟩ := h.companion_succ (q := 0) (c := Fin.last L) (by simp [h.cp_last]) i
    obtain ⟨e3, e4⟩ := h.companion_succ (q := 1) (c := 0) h.cp_zero i
    have hX : G.X (colAt cp k 0) = rowAt rp k 0 := by rw [h.G_X, if_pos rfl]
    have h1 : (if rp (Fin.last L) < rp i then (1 : ℤ) else 0) = 1 :=
      if_pos (Fin.lt_def.2 (by rw [h.rp_last, Fin.val_zero]; exact h.one_le_rp hi))
    rw [show 1 + n * (2 - 1) = (colAt cp k 0 : ℕ) + 1 by rw [hk]; omega, Diagram.rowsBelow_succ,
      hk, h.rowsBelow_corner hi hj le_rfl, h.rowsBelow_first hi hj, h.G_O, hX,
      h.rowAt_lt_height hi hj, h.rowAt_lt_height hi hj, show (2 : ℕ) = 0 + 1 + 1 by rfl, e3, e4,
      e1, e2, hz, h1, if_pos (rfl : n = n), show min n (n - 1) = n - 1 by omega]
    simp only [k, Nat.cast_sub (by omega : 1 ≤ n), Ne.symm hi, if_false]
    rw [show min j n = j by omega]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · split_ifs <;> simp_all <;> ring_nf
    · rw [show min (n - 1) (j - 1) = j - 1 by omega]
      simp only [hj0, Nat.cast_sub hj0]
      split_ifs <;> push_cast <;> ring
  | succ q hq ih =>
    set c := cp.symm ⟨q, by omega⟩
    have hcq : (cp c : ℕ) = q := by simp [c]
    have h0 : c ≠ 0 := fun e => by rw [e, h.cp_zero] at hcq; omega
    have hc : c ≠ Fin.last L := fun e => by rw [e, h.cp_last, Fin.val_zero] at hcq; omega
    have hend : 1 + n * (q + 1 - 1) = 1 + n * ((cp c : ℕ) - 1) + n := by
      rw [hcq, Nat.add_sub_cancel, Nat.mul_sub, Nat.mul_one]
      have : n * 1 ≤ n * q := Nat.mul_le_mul_left n (by omega)
      omega
    obtain ⟨e1, e2⟩ := h.companion_succ hcq i
    rw [hend, h.rowsBelow_block hi h0 hc hj le_rfl, hcq, ih (by omega), e1, e2,
      show min j n = j by omega]
    split_ifs <;> push_cast <;> ring

/-- **The line before the single column.** -/
theorem rowsBelow_single {i : Fin (L + 1)} (hi : i ≠ Fin.last L) {j : ℕ} (hj : j ≤ n) :
    G.rowsBelow n (height n rp i j) = n * (J.rowsBelow 0 (rp i) - 1) + met J 0 (rp i) * j +
      n * (if rp (Fin.last L - 1) < rp i then 1 else 0) +
      (if Fin.last L - 1 = i then (j : ℤ) else 0) -
      ((n : ℤ) - 1) * (if rp 0 < rp i then 1 else 0) -
      if 0 = i then ((j - 1 : ℕ) : ℤ) else 0 := by
  have hn := h.two_le_n
  rw [h.rowsBelow_corner hi hj le_rfl, h.rowsBelow_first hi hj, if_pos rfl,
    show min j n = j by omega, show min n (n - 1) = n - 1 by omega,
    show min (n - 1) (j - 1) = j - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

end IsBlownPair

end Grid
