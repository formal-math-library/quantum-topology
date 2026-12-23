/-
Companions of blown grids from block sums.
-/
import Canon.Lemmas.Grid.Torsion.BlockSum
import Canon.Lemmas.Grid.Weight.BlownTop
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# Companions from block sums

A companion of a blown grid is the exchange of the marks of a block sum.  Under the block sum
the top state of the exchanged diagram has its Alexander function added, the edges going down are
added and those going left are added less one.  So the blown framing is additive, and the corner
that the companion needs is kept.

## Main results

* `Grid.Diagram.two_mul_totalAlexander_topState_swapMarks_blockSum`: the top states add.
* `Grid.Diagram.card_X_lt_O_blockSum`, `Grid.Diagram.card_next_lt_blockSum`: the edges.
* `Grid.exists_labelling_swapMarks`: the labelling along the knot and its blown framing.
-/

open Finset

namespace Grid

open GridConcordance (swapMarks)

namespace Diagram

variable {o k : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- The `X`s of the first part. -/
theorem val_blockSum_X_castAdd (h₂ : G₂.IsBlockRight) (i : Fin (o + 1)) :
    ((blockSum G₁ h₂).X (Fin.castAdd k i) : ℕ) = G₁.X i := by
  simp [blockSum, blockX]

/-- The `X`s of the second part. -/
theorem val_blockSum_X_natAdd (h₂ : G₂.IsBlockRight) (j : Fin k) :
    ((blockSum G₁ h₂).X (Fin.natAdd (o + 1) j) : ℕ) = o + G₂.X j.succ := by
  have h := congrArg Fin.val (succ_tailPerm _ h₂.1 j)
  simp only [Fin.val_succ] at h
  simp only [blockSum, blockX, blockPerm_natAdd, Fin.val_natAdd]
  omega

/-- The `O`s of the first part: the last one lies over the first column of the second diagram. -/
theorem val_blockSum_O_castAdd (h₂ : G₂.IsBlockRight) (i : Fin (o + 1)) :
    ((blockSum G₁ h₂).O (Fin.castAdd k i) : ℕ) =
      if i = Fin.last o then o + (G₂.O 0 : ℕ) else (G₁.O i : ℕ) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, l.succ = Fin.last k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, Fin.ext (by have := h₂.k_ne_zero; simp; omega)⟩
  have hlv : (l : ℕ) + 1 = k := by simpa [Fin.ext_iff] using hl
  rcases eq_or_ne i (Fin.last o) with rfl | hi
  · have h := congrArg Fin.val (succ_tailPerm _ h₂.O_mul_swap_zero l)
    simp only [Fin.val_succ, Equiv.Perm.mul_apply, hl, Equiv.swap_apply_right] at h
    simp only [blockSum, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_left, if_pos,
      blockTop_eq_natAdd hlv, blockPerm_natAdd, Fin.val_natAdd]
    omega
  · rw [if_neg hi]
    simp only [blockSum, blockO, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => hi (Fin.castAdd_injective _ _ e))
      (by rw [blockTop_eq_natAdd hlv]; exact (castAdd_lt_natAdd _ _).ne)]
    simp

/-- The `O`s of the second part: the last one is that of the last column of the first diagram. -/
theorem val_blockSum_O_natAdd (h₂ : G₂.IsBlockRight) (j : Fin k) :
    ((blockSum G₁ h₂).O (Fin.natAdd (o + 1) j) : ℕ) =
      if j.succ = Fin.last k then (G₁.O (Fin.last o) : ℕ) else o + (G₂.O j.succ : ℕ) := by
  rcases eq_or_ne j.succ (Fin.last k) with hj | hj
  · have hjv : (j : ℕ) + 1 = k := by simpa [Fin.ext_iff] using hj
    rw [if_pos hj]
    simp only [blockSum, blockO, Equiv.Perm.mul_apply, ← blockTop_eq_natAdd hjv,
      Equiv.swap_apply_right, blockPerm_castAdd, Fin.val_castAdd]
  · have hjv : (j : ℕ) + 1 ≠ k := fun e => hj (Fin.ext (by simpa using e))
    have h := congrArg Fin.val (succ_tailPerm _ h₂.O_mul_swap_zero j)
    simp only [Fin.val_succ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hj] at h
    rw [if_neg hj]
    simp only [blockSum, blockO, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne'
      (fun e => hjv (by have := congrArg Fin.val e; simp at this; omega))]
    simp only [blockPerm_natAdd, Fin.val_natAdd]
    omega

/-- The last `O` of a left summand is below the top row. -/
private theorem IsBlockLeft.val_O_lt (h₁ : G₁.IsBlockLeft) :
    (G₁.O (Fin.last o) : ℕ) < o :=
  Fin.val_lt_last fun e => G₁.O_ne_X _ (e.trans h₁.symm)

/-- The first `O` of a right summand is not in the lowest row. -/
private theorem IsBlockRight.val_O_zero_pos (h₂ : G₂.IsBlockRight) : 0 < (G₂.O 0 : ℕ) :=
  Nat.pos_of_ne_zero fun e => G₂.O_ne_X 0 (by rw [h₂.1]; exact Fin.ext e)

/-- The other `X`s of a right summand are above the lowest row. -/
private theorem IsBlockRight.val_X_succ_pos (h₂ : G₂.IsBlockRight) (j : Fin k) :
    0 < (G₂.X j.succ : ℕ) :=
  Nat.pos_of_ne_zero fun e =>
    Fin.succ_ne_zero j (G₂.X.injective ((Fin.ext e : G₂.X j.succ = 0).trans h₂.1.symm))

/-- Only the last `O` of a right summand is in the lowest row. -/
private theorem IsBlockRight.val_O_pos (h₂ : G₂.IsBlockRight) {c : Fin (k + 1)}
    (hc : c ≠ Fin.last k) : 0 < (G₂.O c : ℕ) :=
  Nat.pos_of_ne_zero fun e => hc (G₂.O.injective ((Fin.ext e : G₂.O c = 0).trans h₂.2.2.symm))

/-- A sum over the pairs of columns of the two parts. -/
private theorem sum_sum_parts (f : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ) :
    ∑ i, ∑ j, f i j =
      (∑ i, ∑ j, f (Fin.castAdd k i) (Fin.castAdd k j)) +
        (∑ i, ∑ j, f (Fin.castAdd k i) (Fin.natAdd (o + 1) j)) +
        ((∑ i, ∑ j, f (Fin.natAdd (o + 1) i) (Fin.castAdd k j)) +
          ∑ i, ∑ j, f (Fin.natAdd (o + 1) i) (Fin.natAdd (o + 1) j)) := by
  rw [Fin.sum_univ_add (fun i => ∑ j, f i j)]
  simp only [Fin.sum_univ_add (f _), Finset.sum_add_distrib]

/-- The pairs of an `X` and an `O` add, plus `o k`. -/
private theorem pairs_XO_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    (∑ i, ∑ j, if i ≤ j ∧ (blockSum G₁ h₂).X i < (blockSum G₁ h₂).O j then (1 : ℤ) else 0) =
      (∑ i, ∑ j, if i ≤ j ∧ G₁.X i < G₁.O j then (1 : ℤ) else 0) +
        (∑ i, ∑ j, if i ≤ j ∧ G₂.X i < G₂.O j then (1 : ℤ) else 0) + o * k := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, l.succ = Fin.last k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, Fin.ext (by have := h₂.k_ne_zero; simp; omega)⟩
  have hO0 := h₂.val_O_zero_pos
  have hw := h₁.val_O_lt
  set c : Fin (o + 1) → ℤ := fun i => if G₁.X i < G₁.O (Fin.last o) then 0 else 1
  have e1 : ∀ i i', (if Fin.castAdd k i ≤ Fin.castAdd k i' ∧
      (blockSum G₁ h₂).X (Fin.castAdd k i) < (blockSum G₁ h₂).O (Fin.castAdd k i')
        then (1 : ℤ) else 0) =
      (if i ≤ i' ∧ G₁.X i < G₁.O i' then 1 else 0) + if i' = Fin.last o then c i else 0 := by
    intro i i'
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castAdd, val_blockSum_X_castAdd h₂,
      val_blockSum_O_castAdd h₂, c]
    have := (G₁.X i).isLt
    have := i.isLt
    by_cases hi : i' = Fin.last o
    · subst hi
      simp only [if_pos, Fin.val_last]
      split_ifs <;> omega
    · simp [hi]
  have e2 : ∀ i j, (if Fin.castAdd k i ≤ Fin.natAdd (o + 1) j ∧
      (blockSum G₁ h₂).X (Fin.castAdd k i) < (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j)
        then (1 : ℤ) else 0) = 1 - if j = l then c i else 0 := by
    intro i j
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd, val_blockSum_X_castAdd h₂,
      val_blockSum_O_natAdd h₂, c]
    have := (G₁.X i).isLt
    have := i.isLt
    rcases eq_or_ne j l with rfl | hj
    · simp only [hl, if_pos]
      split_ifs <;> omega
    · have hj' : j.succ ≠ Fin.last k := fun e => hj (Fin.succ_injective _ (e.trans hl.symm))
      have := h₂.val_O_pos hj'
      rw [if_neg hj', if_neg hj, if_pos (by omega), sub_zero]
  have e3 : ∀ (j : Fin k) (i : Fin (o + 1)), ¬ Fin.natAdd (o + 1) j ≤ Fin.castAdd k i :=
    fun j i => not_le.2 (castAdd_lt_natAdd i j)
  have e4 : ∀ j j', (if Fin.natAdd (o + 1) j ≤ Fin.natAdd (o + 1) j' ∧
      (blockSum G₁ h₂).X (Fin.natAdd (o + 1) j) < (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j')
        then (1 : ℤ) else 0) =
      if j.succ ≤ j'.succ ∧ G₂.X j.succ < G₂.O j'.succ then 1 else 0 := by
    intro j j'
    simp only [Fin.lt_def, Fin.le_def, Fin.val_natAdd, Fin.val_succ, val_blockSum_X_natAdd h₂,
      val_blockSum_O_natAdd h₂]
    have := h₂.val_X_succ_pos j
    by_cases hj : j'.succ = Fin.last k
    · have h0 : (G₂.O j'.succ : ℕ) = 0 := by rw [hj, h₂.2.2]; rfl
      rw [if_pos hj]
      split_ifs <;> omega
    · rw [if_neg hj]
      split_ifs <;> omega
  have e5 : ∀ j : Fin k, (if (0 : Fin (k + 1)) ≤ j.succ ∧ G₂.X 0 < G₂.O j.succ
      then (1 : ℤ) else 0) = 1 - if j = l then 1 else 0 := by
    intro j
    rcases eq_or_ne j l with rfl | hj
    · simp [hl, h₂.2.2]
    · have hj' : j.succ ≠ Fin.last k := fun e => hj (Fin.succ_injective _ (e.trans hl.symm))
      rw [if_pos ⟨Fin.zero_le _, by rw [h₂.1, Fin.lt_def]; exact h₂.val_O_pos hj'⟩, if_neg hj,
        sub_zero]
  have e6 : (if (0 : Fin (k + 1)) ≤ 0 ∧ G₂.X 0 < G₂.O 0 then (1 : ℤ) else 0) = 1 :=
    if_pos ⟨le_rfl, by rw [h₂.1, Fin.lt_def]; exact hO0⟩
  have e7 : ∀ j : Fin k, ¬ j.succ ≤ (0 : Fin (k + 1)) := fun j => not_le.2 (Fin.succ_pos j)
  rw [sum_sum_parts]
  simp only [e1, e2, e3, e4, false_and, if_false, Finset.sum_const_zero, zero_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_succ (fun i : Fin (k + 1) =>
    ∑ j, if i ≤ j ∧ G₂.X i < G₂.O j then (1 : ℤ) else 0)]
  simp only [Fin.sum_univ_succ (n := k), e5, e6, e7, false_and, if_false, zero_add,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The pairs of two `O`s add, plus `o k`. -/
private theorem pairs_OO_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    (∑ i, ∑ j, if i < j ∧ (blockSum G₁ h₂).O i < (blockSum G₁ h₂).O j then (1 : ℤ) else 0) =
      (∑ i, ∑ j, if i < j ∧ G₁.O i < G₁.O j then (1 : ℤ) else 0) +
        (∑ i, ∑ j, if i < j ∧ G₂.O i < G₂.O j then (1 : ℤ) else 0) + o * k := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, l.succ = Fin.last k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, Fin.ext (by have := h₂.k_ne_zero; simp; omega)⟩
  have hO0 := h₂.val_O_zero_pos
  have hw := h₁.val_O_lt
  set c : Fin (o + 1) → ℤ := fun i =>
    if i = Fin.last o ∨ G₁.O i < G₁.O (Fin.last o) then 0 else 1
  set g : Fin k → ℤ := fun j => if G₂.O 0 < G₂.O j.succ then 1 else 0
  have e1 : ∀ i i', (if Fin.castAdd k i < Fin.castAdd k i' ∧
      (blockSum G₁ h₂).O (Fin.castAdd k i) < (blockSum G₁ h₂).O (Fin.castAdd k i')
        then (1 : ℤ) else 0) =
      (if i < i' ∧ G₁.O i < G₁.O i' then 1 else 0) + if i' = Fin.last o then c i else 0 := by
    intro i i'
    simp only [Fin.lt_def, Fin.val_castAdd, val_blockSum_O_castAdd h₂, c]
    have := (G₁.O i).isLt
    have := i'.isLt
    have := Fin.val_last o
    by_cases hi : i = Fin.last o
    · subst hi
      simp only [if_pos, true_or, Fin.val_last, ite_self, add_zero]
      split_ifs <;> omega
    · have : (i : ℕ) < o := Fin.val_lt_last hi
      by_cases hi' : i' = Fin.last o
      · subst hi'
        simp only [↓reduceIte, hi, false_or, Fin.val_last]
        split_ifs <;> omega
      · simp [hi, hi']
  have e2 : ∀ i j, (if Fin.castAdd k i < Fin.natAdd (o + 1) j ∧
      (blockSum G₁ h₂).O (Fin.castAdd k i) < (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j)
        then (1 : ℤ) else 0) =
      1 + (if i = Fin.last o then g j - 1 else 0) - if j = l then c i else 0 := by
    intro i j
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, val_blockSum_O_castAdd h₂,
      val_blockSum_O_natAdd h₂, c, g]
    have := (G₁.O i).isLt
    have := i.isLt
    have := Fin.val_last o
    have := Fin.val_last k
    have : (G₂.O (Fin.last k) : ℕ) = 0 := by rw [h₂.2.2]; rfl
    rcases eq_or_ne j l with rfl | hj
    · have h0 : (G₂.O j.succ : ℕ) = 0 := by rw [hl, h₂.2.2]; rfl
      by_cases hi : i = Fin.last o
      · subst hi
        simp only [↓reduceIte, hl, true_or, Fin.val_last]
        split_ifs <;> omega
      · simp only [↓reduceIte, hl, hi, false_or]
        split_ifs <;> omega
    · have hj' : j.succ ≠ Fin.last k := fun e => hj (Fin.succ_injective _ (e.trans hl.symm))
      have := h₂.val_O_pos hj'
      by_cases hi : i = Fin.last o
      · subst hi
        simp only [if_neg hj', if_pos, if_neg hj, Fin.val_last]
        split_ifs <;> omega
      · simp only [if_neg hj', if_neg hi, if_neg hj]
        split_ifs <;> omega
  have e3 : ∀ (j : Fin k) (i : Fin (o + 1)), ¬ Fin.natAdd (o + 1) j < Fin.castAdd k i :=
    fun j i => (castAdd_lt_natAdd i j).asymm
  have e4 : ∀ j j', (if Fin.natAdd (o + 1) j < Fin.natAdd (o + 1) j' ∧
      (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j) < (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j')
        then (1 : ℤ) else 0) =
      if j.succ < j'.succ ∧ G₂.O j.succ < G₂.O j'.succ then 1 else 0 := by
    intro j j'
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_succ, val_blockSum_O_natAdd h₂]
    have := j'.isLt
    by_cases hj : j.succ = Fin.last k
    · have : (j : ℕ) + 1 = k := by simpa [Fin.ext_iff] using hj
      rw [if_neg (by omega), if_neg (by omega)]
    · have := h₂.val_O_pos hj
      by_cases hj' : j'.succ = Fin.last k
      · have h0 : (G₂.O j'.succ : ℕ) = 0 := by rw [hj', h₂.2.2]; rfl
        simp only [if_neg hj, if_pos hj']
        split_ifs <;> omega
      · simp only [if_neg hj, if_neg hj']
        split_ifs <;> omega
  have e5 : ∀ j : Fin k, (if (0 : Fin (k + 1)) < j.succ ∧ G₂.O 0 < G₂.O j.succ
      then (1 : ℤ) else 0) = g j := fun j => by simp [g, Fin.succ_pos]
  have e6 : (if (0 : Fin (k + 1)) < 0 ∧ G₂.O 0 < G₂.O 0 then (1 : ℤ) else 0) = 0 := by simp
  have e7 : ∀ j : Fin k, ¬ j.succ < (0 : Fin (k + 1)) := fun j => Fin.not_lt_zero _
  rw [sum_sum_parts]
  simp only [e1, e2, e3, e4, false_and, if_false, Finset.sum_const_zero, zero_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [Fin.sum_univ_succ (fun i : Fin (k + 1) =>
    ∑ j, if i < j ∧ G₂.O i < G₂.O j then (1 : ℤ) else 0)]
  simp only [Fin.sum_univ_succ (n := k), e5, e6, e7, false_and, if_false, zero_add]
  push_cast
  ring

/-- The pairs of two `X`s add, plus `o k`. -/
private theorem pairs_XX_blockSum (h₂ : G₂.IsBlockRight) :
    (∑ i, ∑ j, if i < j ∧ (blockSum G₁ h₂).X i < (blockSum G₁ h₂).X j then (1 : ℤ) else 0) =
      (∑ i, ∑ j, if i < j ∧ G₁.X i < G₁.X j then (1 : ℤ) else 0) +
        (∑ i, ∑ j, if i < j ∧ G₂.X i < G₂.X j then (1 : ℤ) else 0) + o * k := by
  have e1 : ∀ i i', (if Fin.castAdd k i < Fin.castAdd k i' ∧
      (blockSum G₁ h₂).X (Fin.castAdd k i) < (blockSum G₁ h₂).X (Fin.castAdd k i')
        then (1 : ℤ) else 0) = if i < i' ∧ G₁.X i < G₁.X i' then 1 else 0 := by
    intro i i'
    simp only [Fin.lt_def, Fin.val_castAdd, val_blockSum_X_castAdd h₂]
  have e2 : ∀ i j, (if Fin.castAdd k i < Fin.natAdd (o + 1) j ∧
      (blockSum G₁ h₂).X (Fin.castAdd k i) < (blockSum G₁ h₂).X (Fin.natAdd (o + 1) j)
        then (1 : ℤ) else 0) = 1 := by
    intro i j
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, val_blockSum_X_castAdd h₂,
      val_blockSum_X_natAdd h₂]
    have := h₂.val_X_succ_pos j
    have := (G₁.X i).isLt
    have := i.isLt
    rw [if_pos]
    omega
  have e3 : ∀ (j : Fin k) (i : Fin (o + 1)), ¬ Fin.natAdd (o + 1) j < Fin.castAdd k i :=
    fun j i => (castAdd_lt_natAdd i j).asymm
  have e4 : ∀ j j', (if Fin.natAdd (o + 1) j < Fin.natAdd (o + 1) j' ∧
      (blockSum G₁ h₂).X (Fin.natAdd (o + 1) j) < (blockSum G₁ h₂).X (Fin.natAdd (o + 1) j')
        then (1 : ℤ) else 0) =
      if j.succ < j'.succ ∧ G₂.X j.succ < G₂.X j'.succ then 1 else 0 := by
    intro j j'
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_succ, val_blockSum_X_natAdd h₂]
    refine if_congr (by omega) rfl rfl
  have e5 : ∀ j : Fin k, (if (0 : Fin (k + 1)) < j.succ ∧ G₂.X 0 < G₂.X j.succ
      then (1 : ℤ) else 0) = 1 := fun j =>
    if_pos ⟨Fin.succ_pos j, by rw [h₂.1, Fin.lt_def]; exact h₂.val_X_succ_pos j⟩
  have e6 : (if (0 : Fin (k + 1)) < 0 ∧ G₂.X 0 < G₂.X 0 then (1 : ℤ) else 0) = 0 := by simp
  have e7 : ∀ j : Fin k, ¬ j.succ < (0 : Fin (k + 1)) := fun j => Fin.not_lt_zero _
  rw [sum_sum_parts]
  simp only [e1, e2, e3, e4, false_and, if_false, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_succ (fun i : Fin (k + 1) =>
    ∑ j, if i < j ∧ G₂.X i < G₂.X j then (1 : ℤ) else 0)]
  simp only [Fin.sum_univ_succ (n := k), e5, e6, e7, false_and, if_false, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The top states of exchanged block sums add.** -/
theorem two_mul_totalAlexander_topState_swapMarks_blockSum (h₁ : G₁.IsBlockLeft)
    (h₂ : G₂.IsBlockRight) (hG₁ : ∀ i j, (swapMarks G₁).comp i = (swapMarks G₁).comp j)
    (hG₂ : ∀ i j, (swapMarks G₂).comp i = (swapMarks G₂).comp j)
    (hG : ∀ i j, (swapMarks (blockSum G₁ h₂)).comp i = (swapMarks (blockSum G₁ h₂)).comp j) :
    2 * (swapMarks (blockSum G₁ h₂)).totalAlexander (swapMarks (blockSum G₁ h₂)).topState =
      2 * (swapMarks G₁).totalAlexander (swapMarks G₁).topState +
        2 * (swapMarks G₂).totalAlexander (swapMarks G₂).topState := by
  have key : ∀ (N p : ℕ) (_ : N = p + 1) (G : Diagram N),
      (∀ i j, (swapMarks G).comp i = (swapMarks G).comp j) →
      2 * (swapMarks G).totalAlexander (swapMarks G).topState =
        2 * (∑ i, ∑ j, if i ≤ j ∧ G.X i < G.O j then 1 else 0) -
          (∑ i, ∑ j, if i < j ∧ G.X i < G.X j then 1 else 0) -
          (∑ i, ∑ j, if i < j ∧ G.O i < G.O j then 1 else 0) - (p : ℤ) := by
    intro N p e G h
    subst e
    exact two_mul_totalAlexander_topState (swapMarks G) h
  rw [key (o + 1 + k) (o + k) (by omega) _ hG, key _ o rfl _ hG₁, key _ k rfl _ hG₂,
    pairs_XO_blockSum h₁ h₂, pairs_OO_blockSum h₁ h₂, pairs_XX_blockSum h₂]
  push_cast
  ring

/-- **The edges going up in the exchanged diagram add.** -/
theorem card_X_lt_O_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    (∑ i, if (blockSum G₁ h₂).X i < (blockSum G₁ h₂).O i then (1 : ℤ) else 0) =
      (∑ i, if G₁.X i < G₁.O i then (1 : ℤ) else 0) +
        ∑ i, if G₂.X i < G₂.O i then (1 : ℤ) else 0 := by
  have hO0 := h₂.val_O_zero_pos
  have hw := h₁.val_O_lt
  have e1 : ∀ i, (if (blockSum G₁ h₂).X (Fin.castAdd k i) < (blockSum G₁ h₂).O (Fin.castAdd k i)
      then (1 : ℤ) else 0) =
      (if G₁.X i < G₁.O i then 1 else 0) + if i = Fin.last o then 1 else 0 := by
    intro i
    simp only [Fin.lt_def, val_blockSum_X_castAdd h₂, val_blockSum_O_castAdd h₂]
    rcases eq_or_ne i (Fin.last o) with rfl | hi
    · have : (G₁.X (Fin.last o) : ℕ) = o := by rw [h₁]; simp
      simp only [if_pos]
      split_ifs <;> omega
    · simp [hi]
  have e2 : ∀ j, (if (blockSum G₁ h₂).X (Fin.natAdd (o + 1) j) <
      (blockSum G₁ h₂).O (Fin.natAdd (o + 1) j) then (1 : ℤ) else 0) =
      if G₂.X j.succ < G₂.O j.succ then 1 else 0 := by
    intro j
    simp only [Fin.lt_def, val_blockSum_X_natAdd h₂, val_blockSum_O_natAdd h₂]
    by_cases hj : j.succ = Fin.last k
    · have h0 : (G₂.O j.succ : ℕ) = 0 := by rw [hj, h₂.2.2]; rfl
      rw [if_pos hj]
      split_ifs <;> omega
    · rw [if_neg hj]
      split_ifs <;> omega
  rw [Fin.sum_univ_add, Fin.sum_univ_succ (n := k)]
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [if_pos (by rw [h₂.1, Fin.lt_def]; exact hO0)]
  ring

/-- The row of an `O` of a diagram is that of the `X` of the next column. -/
private theorem X_next_eq {N : ℕ} (G : Diagram N) (c : Fin N) : G.X (G.next c) = G.O c := by
  simp [next]

/-- **The edges going left in the exchanged diagram add less one.** -/
theorem card_next_lt_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    (∑ i, if (blockSum G₁ h₂).next i < i then (1 : ℤ) else 0) + 1 =
      (∑ i, if G₁.next i < i then (1 : ℤ) else 0) +
        ∑ i, if G₂.next i < i then (1 : ℤ) else 0 := by
  have hO0 := h₂.val_O_zero_pos
  have hw := h₁.val_O_lt
  have hX := (blockSum G₁ h₂).X.injective
  have hlast : G₁.next (Fin.last o) < Fin.last o :=
    lt_of_le_of_ne (Fin.le_last _) fun e => G₁.O_ne_X (Fin.last o) (by
      rw [← X_next_eq G₁, e])
  have e1 : ∀ i, (if (blockSum G₁ h₂).next (Fin.castAdd k i) < Fin.castAdd k i
      then (1 : ℤ) else 0) =
      (if G₁.next i < i then 1 else 0) - if i = Fin.last o then 1 else 0 := by
    intro i
    rcases eq_or_ne i (Fin.last o) with rfl | hi
    · have hc : G₂.next 0 ≠ 0 := fun e => G₂.O_ne_X 0 (by rw [← X_next_eq G₂, e])
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hc
      have : (blockSum G₁ h₂).next (Fin.castAdd k (Fin.last o)) = Fin.natAdd (o + 1) j :=
        hX (Fin.ext (by rw [X_next_eq, val_blockSum_O_castAdd h₂, if_pos rfl,
          val_blockSum_X_natAdd h₂, hj, X_next_eq]))
      rw [this, if_pos hlast, if_pos rfl, if_neg (castAdd_lt_natAdd _ _).asymm]
      rfl
    · have : (blockSum G₁ h₂).next (Fin.castAdd k i) = Fin.castAdd k (G₁.next i) :=
        hX (Fin.ext (by rw [X_next_eq, val_blockSum_O_castAdd h₂, if_neg hi,
          val_blockSum_X_castAdd h₂, X_next_eq]))
      rw [this, if_neg hi, sub_zero]
      simp only [Fin.lt_def, Fin.val_castAdd]
  have e2 : ∀ j, (if (blockSum G₁ h₂).next (Fin.natAdd (o + 1) j) < Fin.natAdd (o + 1) j
      then (1 : ℤ) else 0) = if G₂.next j.succ < j.succ then 1 else 0 := by
    intro j
    by_cases hj : j.succ = Fin.last k
    · have : (blockSum G₁ h₂).next (Fin.natAdd (o + 1) j) =
          Fin.castAdd k (G₁.next (Fin.last o)) :=
        hX (Fin.ext (by rw [X_next_eq, val_blockSum_O_natAdd h₂, if_pos hj,
          val_blockSum_X_castAdd h₂, X_next_eq]))
      have h0 : G₂.next j.succ = 0 := G₂.X.injective (by rw [X_next_eq, hj, h₂.2.2, h₂.1])
      rw [this, h0, if_pos (castAdd_lt_natAdd _ _), if_pos (Fin.succ_pos j)]
    · have hc : G₂.next j.succ ≠ 0 := fun e => (h₂.val_O_pos hj).ne'
        (by rw [← X_next_eq G₂, e, h₂.1]; rfl)
      obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hc
      have : (blockSum G₁ h₂).next (Fin.natAdd (o + 1) j) = Fin.natAdd (o + 1) j' :=
        hX (Fin.ext (by rw [X_next_eq, val_blockSum_O_natAdd h₂, if_neg hj,
          val_blockSum_X_natAdd h₂, hj', X_next_eq]))
      rw [this, ← hj']
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_succ, add_lt_add_iff_left,
        add_lt_add_iff_right]
  rw [Fin.sum_univ_add, Fin.sum_univ_succ (n := k)]
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [if_neg (Fin.not_lt_zero _)]
  ring

/-- The block sum is a left summand again. -/
theorem X_blockSum_top (h₂ : G₂.IsBlockRight) {m : ℕ} (hm : m + 1 = o + 1 + k) :
    ((blockSum G₁ h₂).X (Fin.cast hm (Fin.last m)) : ℕ) = o + k := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, l.succ = Fin.last k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, Fin.ext (by have := h₂.k_ne_zero; simp; omega)⟩
  have hlv : (l : ℕ) + 1 = k := by simpa [Fin.ext_iff] using hl
  rw [show Fin.cast hm (Fin.last m) = Fin.natAdd (o + 1) l from Fin.ext (by simp; omega),
    val_blockSum_X_natAdd h₂, hl, h₂.2.1, Fin.val_last]

end Diagram

/-- **A labelling along the knot of an exchanged diagram.**  If all columns lie on one component
and the `O` of the first column and the `X` of the second are in the lowest row, the columns and
rows of the exchanged diagram are numbered along the knot, starting from the second column, and
the blown framing is read from the edges and the top state. -/
theorem exists_labelling_swapMarks {L : ℕ} (G : Diagram (L + 1))
    (hG : ∀ i j, (swapMarks G).comp i = (swapMarks G).comp j)
    (hO : G.O 0 = 0) (hX : G.X 1 = 0) :
    ∃ cp rp : Equiv.Perm (Fin (L + 1)),
      (∀ i, (swapMarks G).O (cp i) = rp (i - 1)) ∧ (∀ i, (swapMarks G).X (cp i) = rp i) ∧
        cp 0 = 1 ∧ cp (Fin.last L) = 0 ∧ rp (Fin.last L) = 0 ∧
        rp 0 = G.O 1 ∧ rp (Fin.last L - 1) = G.X 0 ∧
        blownFraming cp rp = 1 + (∑ i, if G.X i < G.O i then (1 : ℤ) else 0) -
          (∑ i, if G.next i < i then (1 : ℤ) else 0) -
          2 * (swapMarks G).totalAlexander (swapMarks G).topState := by
  set σ : Equiv.Perm (Fin (L + 1)) := G.next
  have hσ : σ = (swapMarks G).next⁻¹ := by
    simp [σ, Diagram.next, GridConcordance.swapMarks]
  have hne : ∀ c, σ c ≠ c := fun c e => G.O_ne_X c (by
    have h := congrArg G.X e
    simpa [σ, Diagram.next] using h)
  have hcyc : σ.IsCycle := by
    refine ⟨1, hne 1, fun y _ => ?_⟩
    rw [hσ, Equiv.Perm.sameCycle_inv]
    exact Quotient.exact (hG 1 y)
  have hord : orderOf σ = L + 1 := by
    rw [hcyc.orderOf, show σ.support = Finset.univ from
      Finset.eq_univ_of_forall fun c => Equiv.Perm.mem_support.2 (hne c), Finset.card_univ,
      Fintype.card_fin]
  have hper : ∀ a : ℕ, (σ ^ (a % (L + 1))) 1 = (σ ^ a) 1 := fun a => by
    have h := congrArg (fun τ : Equiv.Perm (Fin (L + 1)) => τ 1) (pow_mod_orderOf σ a)
    simp only [hord] at h
    exact h
  set f : Fin (L + 1) → Fin (L + 1) := fun i => (σ ^ (i : ℕ)) 1
  have hinj : Function.Injective f := fun i j h => by
    by_contra hij
    wlog hlt : i < j generalizing i j with H
    · exact H j i h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
    have h1 : (σ ^ ((j : ℕ) - i)) 1 = 1 := by
      apply (σ ^ (i : ℕ)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Fin.le_def.1 hlt.le)]
      exact h.symm
    have h2 := (hcyc.pow_eq_one_iff' (hne 1)).2 h1
    have h3 := Nat.le_of_dvd (by rw [Fin.lt_def] at hlt; omega) (orderOf_dvd_of_pow_eq_one h2)
    have := j.isLt
    omega
  set cp : Equiv.Perm (Fin (L + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hcp : ∀ i, cp i = (σ ^ (i : ℕ)) 1 := fun i => rfl
  have hstep : ∀ i, cp (i + 1) = σ (cp i) := fun i => by
    rw [hcp, hcp, ← Equiv.Perm.mul_apply, ← pow_succ', Fin.val_add, Fin.val_one', Nat.add_mod_mod,
      hper]
  have hprev : ∀ i, cp i = σ (cp (i - 1)) := fun i => by rw [← hstep, sub_add_cancel]
  have h0 : cp 0 = 1 := by rw [hcp]; simp
  have hlast : cp (Fin.last L) = 0 := by
    have h := hstep (Fin.last L)
    rw [Fin.last_add_one, h0] at h
    refine σ.injective (h.symm.trans (G.X.injective ?_))
    simp [σ, Diagram.next, hO, hX]
  set rp : Equiv.Perm (Fin (L + 1)) := cp.trans G.O
  have hO' : ∀ i, (swapMarks G).O (cp i) = rp (i - 1) := fun i => by
    rw [hprev i]
    simp [rp, σ, Diagram.next, GridConcordance.swapMarks]
  have hX' : ∀ i, (swapMarks G).X (cp i) = rp i := fun i => rfl
  refine ⟨cp, rp, hO', hX', h0, hlast, by simp [rp, hlast, hO], by simp [rp, h0], ?_, ?_⟩
  · rw [← hO' (Fin.last L), hlast]
    rfl
  · have h := two_mul_totalAlexander_topState_add_blownFraming cp rp (swapMarks G) hO' hX' hG
    have hu : (∑ i, if rp (i - 1) < rp i then (1 : ℤ) else 0) =
        ∑ i, if G.X i < G.O i then (1 : ℤ) else 0 := by
      rw [← Equiv.sum_comp cp fun c => if G.X c < G.O c then (1 : ℤ) else 0]
      exact Finset.sum_congr rfl fun i _ => by rw [← hO' i, ← hX' i]; rfl
    have hl : (∑ i, if cp i < cp (i - 1) then (1 : ℤ) else 0) =
        ∑ i, if G.next i < i then (1 : ℤ) else 0 := by
      rw [← Equiv.sum_comp ((Equiv.subRight 1).trans cp)
        fun c => if G.next c < c then (1 : ℤ) else 0]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Equiv.trans_apply, Equiv.subRight_apply, hprev i]; rfl
    rw [hu, hl] at h
    linarith

end Grid
