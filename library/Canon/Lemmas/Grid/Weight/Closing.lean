/-
The weight of a blown grid at the parameter two over the number of strands.
-/
import Canon.Lemmas.Grid.Weight.BlownGrid
import Canon.Lemmas.Grid.Weight.Extract

/-!
# Closing a bundle

At `t = 2 / n` the weight of a blown grid differs from the sum of the Maslov counts of the
placements of its open bundle by the counts in `n - 1` rectangles of width at most `n` and by
`n (n - 1)` times the blown framing of the companion, whatever its size, up to `n ^ 2`.

## Main definitions

* `Grid.blownFraming`: the framing of the parallel strands.

## Main results

* `Grid.exists_blownGrid_hasWeightClass`: a class of weight `(25 n - (n - 1) κ) / 2` at `2 / n`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

variable {n L N : ℕ}

/-- The indicator that the second of two cells lies above and to the right of the first. -/
private def aboveRight (p p' : Fin N × Fin N) : ℤ :=
  if p.1 < p'.1 ∧ p.2 < p'.2 then 1 else 0

/-- The sum over the marks of a placement. -/
private def markSum (f : Fin N → Fin N) (F : Fin N × Fin N → ℤ) : ℤ := ∑ c, F (c, f c)

/-- The part of a Maslov count that is linear in the marks. -/
private def stateMark (x : Fin N → Fin N) (p : Fin N × Fin N) : ℤ :=
  -(∑ i, if i ≤ p.1 ∧ x i ≤ p.2 then 1 else 0) - ∑ i, if p.1 < i ∧ p.2 < x i then 1 else 0

/-- A Maslov count as a polynomial of degree two in the marks. -/
private theorem maslovSum_eq_markSum (f x : Fin N → Fin N) :
    maslovSum f x = markSum x (fun p => markSum x (aboveRight p)) + markSum f (stateMark x) +
      markSum f (fun p => markSum f (aboveRight p)) := by
  simp only [maslovSum, markSum, stateMark, aboveRight, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => if i ≤ j ∧ x i ≤ f j then (1 : ℤ) else 0)]
  ring

/-- Sums over marks are linear. -/
private theorem markSum_add (f : Fin N → Fin N) (F F' : Fin N × Fin N → ℤ) :
    markSum f (fun p => F p + F' p) = markSum f F + markSum f F' :=
  Finset.sum_add_distrib

/-- The `O` and the `X` of the companion column `i`, as a difference of the two values. -/
private def companionMark (cp rp : Equiv.Perm (Fin (L + 1))) (i : Fin (L + 1))
    (F : Fin (L + 1) × Fin (L + 1) → ℤ) : ℤ :=
  F (cp i, rp i) - F (cp i, rp (i - 1))

/-- **The blown framing** of a companion grid: the sum of the products of signs of its pairs of
marks of which the second lies above and to the right of the first.  It is the pairing of a
parallel strand with one below and to the left of it. -/
def blownFraming (cp rp : Equiv.Perm (Fin (L + 1))) : ℤ :=
  ∑ i, companionMark cp rp i (fun p => ∑ i', companionMark cp rp i' (aboveRight p))

/-- The strand `k` as a difference of values. -/
private def strandDiff (cp rp : Equiv.Perm (Fin (L + 1))) (k : Fin n)
    (F : Fin (n * L + 1) × Fin (n * L + 1) → ℤ) : ℤ :=
  ∑ i, (F (colAt cp k i, rowAt rp k i) - F (colAt cp k i, rowAt rp k (i - 1)))

/-- The rectangles by which the closed grid differs from the bundle. -/
private def boxes (cp rp : Equiv.Perm (Fin (L + 1))) (π : Equiv.Perm (Fin n)) (b : Fin n)
    (F : Fin (n * L + 1) × Fin (n * L + 1) → ℤ) : ℤ :=
  ∑ k ∈ univ.erase b,
    (F (colAt cp b 0, rowAt rp (π k) 0) + F (colAt cp k (Fin.last L), rowAt rp b (Fin.last L)) -
      F (colAt cp b 0, rowAt rp b (Fin.last L)) -
      F (colAt cp k (Fin.last L), rowAt rp (π k) 0))

/-- The line `z` is one position whatever the strand. -/
private theorem blowPos_self (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k k' : Fin n) :
    blowPos e z k z = blowPos e z k' z :=
  (blowPos_eq_iff e z k k' z z).2 ⟨rfl, Or.inl rfl⟩

/-- A sum over all columns. -/
theorem sum_colAt (cp : Equiv.Perm (Fin (L + 1))) (b : Fin n)
    (F : Fin (n * L + 1) → ℤ) :
    ∑ c, F c = F (colAt cp b 0) + ∑ k, ∑ i ∈ univ.erase 0, F (colAt cp k i) := by
  classical
  rw [← Finset.sum_product',
    ← Finset.add_sum_erase _ F (Finset.mem_univ (colAt cp b 0))]
  congr 1
  refine (Finset.sum_bij (fun p _ => colAt cp p.1 p.2) (fun p hp => ?_) (fun p hp p' _ e => ?_)
    (fun c hc => ?_) fun _ _ => rfl).symm
  · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp
    exact Finset.mem_erase.2 ⟨fun e => hp ((blowPos_eq_iff cp 0 _ _ _ _).1 e).1, mem_univ _⟩
  · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp
    obtain ⟨h1, h2⟩ := (blowPos_eq_iff cp 0 _ _ _ _).1 e
    exact Prod.ext (h2.resolve_left hp) h1
  · obtain ⟨k, i, rfl⟩ := exists_blowPos_eq b.pos cp 0 c
    refine ⟨(k, i), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    rintro rfl
    exact (Finset.mem_erase.1 hc).1 (blowPos_self cp 0 k b)

/-- Two parallel strands. -/
private theorem strandDiff_strandDiff (hL : L ≠ 0) (cp rp : Equiv.Perm (Fin (L + 1)))
    (k l : Fin n) :
    strandDiff cp rp k (fun p => strandDiff cp rp l (aboveRight p)) =
      blownFraming cp rp - if k < l then 1 else 0 := by
  classical
  set A : ℤ := if k < l then 1 else 0 with hA
  -- the indicator splits
  set u : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ := fun i j i' j' =>
    aboveRight (cp i, rp j) (cp i', rp j') +
      A * (if i = i' ∧ i ≠ 0 ∧ rp j < rp j' then 1 else 0) +
      A * (if cp i < cp i' ∧ j = j' ∧ j ≠ Fin.last L then 1 else 0) +
      A * (if i = i' ∧ i ≠ 0 ∧ j = j' ∧ j ≠ Fin.last L then 1 else 0)
  have hsplit : ∀ i j i' j', aboveRight (colAt cp k i, rowAt rp k j)
      (colAt cp l i', rowAt rp l j') = u i j i' j' := by
    intro i j i' j'
    simp only [u, hA, aboveRight, colAt, rowAt, blowPos_lt_iff]
    by_cases h1 : cp i < cp i' <;> by_cases h2 : rp j < rp j'
    · have e1 : i ≠ i' := fun e => absurd (e ▸ h1) (lt_irrefl _)
      have e2 : j ≠ j' := fun e => absurd (e ▸ h2) (lt_irrefl _)
      simp [h1, h2, e1, e2]
    · have e1 : i ≠ i' := fun e => absurd (e ▸ h1) (lt_irrefl _)
      by_cases h3 : j = j' ∧ j ≠ Fin.last L <;> by_cases h4 : k < l <;>
        simp [h1, h2, e1, h3, h4]
    · have e2 : j ≠ j' := fun e => absurd (e ▸ h2) (lt_irrefl _)
      by_cases h3 : i = i' ∧ i ≠ 0 <;> by_cases h4 : k < l <;>
        simp [h1, h2, e2, h3, h4]
    · by_cases h3 : i = i' <;> by_cases h4 : k < l <;> simp [h1, h2, h3, h4]
  have hneg : ∀ {a a' : Fin (L + 1)}, a ≠ a' →
      (if a < a' then (1 : ℤ) else 0) + (if a' < a then 1 else 0) = 1 := fun {a a'} h => by
    rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.asymm]
  have hcard : ((univ.erase (0 : Fin (L + 1))).card : ℤ) = L := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hstep : ∀ i : Fin (L + 1), i ≠ 0 → i - 1 ≠ i := fun i hi e => by
    have h1 := congrArg Fin.val e
    rw [Fin.coe_sub_one, if_neg hi] at h1
    have h2 := Fin.val_ne_iff.2 hi
    rw [Fin.val_zero] at h2
    omega
  -- the columns of one block
  have hcolBlock : ∑ i, ∑ i',
      ((if i = i' ∧ i ≠ 0 ∧ rp i < rp i' then (1 : ℤ) else 0) -
          (if i = i' ∧ i ≠ 0 ∧ rp i < rp (i' - 1) then 1 else 0) -
        ((if i = i' ∧ i ≠ 0 ∧ rp (i - 1) < rp i' then 1 else 0) -
          (if i = i' ∧ i ≠ 0 ∧ rp (i - 1) < rp (i' - 1) then 1 else 0))) = -(L : ℤ) := by
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (L + 1)))]
    have h0 : ∀ i' : Fin (L + 1),
        ((if (0 : Fin (L + 1)) = i' ∧ (0 : Fin (L + 1)) ≠ 0 ∧ rp 0 < rp i' then (1 : ℤ) else 0) -
          (if (0 : Fin (L + 1)) = i' ∧ (0 : Fin (L + 1)) ≠ 0 ∧ rp 0 < rp (i' - 1) then 1 else 0) -
        ((if (0 : Fin (L + 1)) = i' ∧ (0 : Fin (L + 1)) ≠ 0 ∧ rp (0 - 1) < rp i' then 1 else 0) -
          (if (0 : Fin (L + 1)) = i' ∧ (0 : Fin (L + 1)) ≠ 0 ∧ rp (0 - 1) < rp (i' - 1)
            then 1 else 0))) = 0 := fun i' => by simp
    rw [Finset.sum_eq_zero fun i' _ => h0 i', zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 := (Finset.mem_erase.1 hi).1
    rw [Finset.sum_eq_single i (fun i' _ hne => by simp [Ne.symm hne]) (by simp)]
    simp only [hi0, ne_eq, not_false_eq_true, true_and, lt_irrefl, if_false, Nat.cast_one]
    linarith [hneg (rp.injective.ne (hstep i hi0))]
  -- the rows of one block
  have hrowBlock : ∑ i, ∑ i',
      ((if cp i < cp i' ∧ i = i' ∧ i ≠ Fin.last L then (1 : ℤ) else 0) -
          (if cp i < cp i' ∧ i = i' - 1 ∧ i ≠ Fin.last L then 1 else 0) -
        ((if cp i < cp i' ∧ i - 1 = i' ∧ i - 1 ≠ Fin.last L then 1 else 0) -
          (if cp i < cp i' ∧ i - 1 = i' - 1 ∧ i - 1 ≠ Fin.last L then 1 else 0))) = -(L : ℤ) := by
    have h1 : ∀ i i' : Fin (L + 1),
        (if cp i < cp i' ∧ i = i' ∧ i ≠ Fin.last L then (1 : ℤ) else 0) = 0 := fun i i' => by
      rw [if_neg]
      rintro ⟨h, rfl, -⟩
      exact lt_irrefl _ h
    have h2 : ∀ i i' : Fin (L + 1),
        (if cp i < cp i' ∧ i - 1 = i' - 1 ∧ i - 1 ≠ Fin.last L then (1 : ℤ) else 0) = 0 :=
      fun i i' => by
      rw [if_neg]
      rintro ⟨h, he, -⟩
      rw [sub_left_inj.1 he] at h
      exact lt_irrefl _ h
    simp only [h1, h2, zero_sub, sub_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h3 : ∀ i : Fin (L + 1), ∑ i',
        (if cp i < cp i' ∧ i = i' - 1 ∧ i ≠ Fin.last L then (1 : ℤ) else 0) =
          if cp i < cp (i + 1) ∧ i ≠ Fin.last L then 1 else 0 := fun i => by
      rw [Finset.sum_eq_single (i + 1) (fun i' _ hne => if_neg fun h => hne (by
        rw [h.2.1, sub_add_cancel])) (by simp), add_sub_cancel_right]
      simp
    have h4 : ∀ i : Fin (L + 1), ∑ i',
        (if cp i < cp i' ∧ i - 1 = i' ∧ i - 1 ≠ Fin.last L then (1 : ℤ) else 0) =
          if cp i < cp (i - 1) ∧ i - 1 ≠ Fin.last L then 1 else 0 := fun i => by
      rw [Finset.sum_eq_single (i - 1) (fun i' _ hne => if_neg fun h => hne h.2.1.symm) (by simp)]
      simp
    simp only [h3, h4]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L + 1)))
      (fun i => if cp i < cp (i - 1) ∧ i - 1 ≠ Fin.last L then (1 : ℤ) else 0)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have h5 : ∑ i : Fin (L + 1), ((if cp i < cp (i + 1) ∧ i ≠ Fin.last L then (1 : ℤ) else 0) +
        (if cp (i + 1) < cp i ∧ i ≠ Fin.last L then 1 else 0)) = L := by
      have hcard' : ((univ.erase (Fin.last L)).card : ℤ) = L := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      rw [← hcard', Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last L))]
      simp only [ne_eq, not_true_eq_false, and_false, if_false, add_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiL := (Finset.mem_erase.1 hi).1
      simp only [hiL, not_false_eq_true, and_true, Nat.cast_one]
      refine hneg (cp.injective.ne fun e => hiL ?_)
      have h6 := congrArg Fin.val e
      rw [Fin.val_add_one] at h6
      split_ifs at h6 with h
      · exact h
      · omega
    rw [Finset.sum_add_distrib] at h5
    linarith
  -- the points of both blocks
  have hsame : ∑ i, ∑ i',
      ((if i = i' ∧ i ≠ 0 ∧ i = i' ∧ i ≠ Fin.last L then (1 : ℤ) else 0) -
          (if i = i' ∧ i ≠ 0 ∧ i = i' - 1 ∧ i ≠ Fin.last L then 1 else 0) -
        ((if i = i' ∧ i ≠ 0 ∧ i - 1 = i' ∧ i - 1 ≠ Fin.last L then 1 else 0) -
          (if i = i' ∧ i ≠ 0 ∧ i - 1 = i' - 1 ∧ i - 1 ≠ Fin.last L then 1 else 0))) =
      2 * (L : ℤ) - 1 := by
    have hLne : Fin.last L ≠ 0 := fun e => hL (by simpa using congrArg Fin.val e)
    have h1 : ∀ i : Fin (L + 1), ∑ i',
        ((if i = i' ∧ i ≠ 0 ∧ i = i' ∧ i ≠ Fin.last L then (1 : ℤ) else 0) -
            (if i = i' ∧ i ≠ 0 ∧ i = i' - 1 ∧ i ≠ Fin.last L then 1 else 0) -
          ((if i = i' ∧ i ≠ 0 ∧ i - 1 = i' ∧ i - 1 ≠ Fin.last L then 1 else 0) -
            (if i = i' ∧ i ≠ 0 ∧ i - 1 = i' - 1 ∧ i - 1 ≠ Fin.last L then 1 else 0))) =
        2 * (if i ≠ 0 then 1 else 0) - if i = Fin.last L then 1 else 0 := fun i => by
      rw [Finset.sum_eq_single i (fun i' _ hne => by simp [Ne.symm hne]) (by simp)]
      by_cases hi : i = 0
      · subst hi
        simp [Ne.symm hLne]
      · have h2 : i - 1 ≠ Fin.last L := fun e => hi (by
          rw [← sub_add_cancel i 1, e, Fin.last_add_one])
        have h3 := hstep i hi
        by_cases hiL : i = Fin.last L
        · simp [hiL ▸ hi, hiL ▸ h2, hiL ▸ h3.symm, hiL]
        · simp [hi, hiL, h2, h3, h3.symm]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.filter_ne' univ (0 : Fin (L + 1)), hcard,
      Finset.filter_eq' univ (Fin.last L), if_pos (Finset.mem_univ _), Finset.card_singleton]
    norm_num
  simp only [strandDiff, hsplit, ← Finset.sum_sub_distrib, u]
  simp only [blownFraming, companionMark, ← Finset.sum_sub_distrib]
  rw [show ∀ s : ℤ, s - A = s + A * -(L : ℤ) + A * -(L : ℤ) + A * (2 * (L : ℤ) - 1) from
    fun s => by ring]
  have hL1 : A * -(L : ℤ) = A * _ := congrArg (A * ·) hcolBlock.symm
  have hL2 : A * -(L : ℤ) = A * _ := congrArg (A * ·) hrowBlock.symm
  have hL3 : A * (2 * (L : ℤ) - 1) = A * _ := congrArg (A * ·) hsame.symm
  rw [hL3]
  nth_rw 2 [hL2]
  rw [hL1]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

/-- An indicator changes only between two numbers. -/
private theorem abs_boxes_le (cp rp : Equiv.Perm (Fin (L + 1))) (π : Equiv.Perm (Fin n))
    (b : Fin n) (hadj : (cp 0 : ℕ) + 1 = cp (Fin.last L) ∨ (cp (Fin.last L) : ℕ) + 1 = cp 0)
    (P Q : Fin (n * L + 1) → Fin (n * L + 1) → Prop) [∀ c i, Decidable (P c i)]
    [∀ c i, Decidable (Q c i)]
    (hP : ∀ c c' i, P c i → ¬ P c' i → min (c : ℕ) c' ≤ i ∧ (i : ℕ) ≤ max (c : ℕ) c') :
    |boxes cp rp π b (fun p => ∑ i, if P p.1 i ∧ Q p.2 i then 1 else 0)| ≤
      (n : ℤ) * (n + 1) := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((n : ℤ) + 1) fun k _ => ?_).trans ?_
  · set V := colAt cp b 0
    set C := colAt cp k (Fin.last L)
    set h := rowAt rp (π k) 0
    set R := rowAt rp b (Fin.last L)
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i : Fin (n * L + 1) =>
      if min (V : ℕ) C ≤ i ∧ (i : ℕ) ≤ max (V : ℕ) C then (1 : ℤ) else 0) fun i _ => ?_).trans ?_
    · by_cases hV : P V i <;> by_cases hC : P C i
      · simp [hV, hC]
        split_ifs <;> simp
      · rw [if_pos (hP _ _ i hV hC)]
        simp [hV, hC]
        split_ifs <;> simp
      · have hm := hP _ _ i hC hV
        rw [min_comm, max_comm] at hm
        rw [if_pos hm]
        simp [hV, hC]
        split_ifs <;> simp
      · simp [hV, hC]
        split_ifs <;> simp
    rw [Finset.sum_boole]
    have hcard : (univ.filter fun i : Fin (n * L + 1) =>
        min (V : ℕ) C ≤ (i : ℕ) ∧ (i : ℕ) ≤ max (V : ℕ) C).card ≤
          (Finset.Icc (min (V : ℕ) C) (max (V : ℕ) C)).card :=
      Finset.card_le_card_of_injOn (fun i => (i : ℕ))
        (fun i hi => Finset.mem_Icc.2 (Finset.mem_filter.1 hi).2) (Fin.val_injective.injOn)
    rw [Nat.card_Icc] at hcard
    have hwidth : max (V : ℕ) C + 1 - min (V : ℕ) C ≤ n + 1 := by
      have hk := k.isLt
      have h0L : (Fin.last L : Fin (L + 1)) ≠ 0 := fun e => by
        rcases hadj with h | h <;> rw [e] at h <;> omega
      simp only [V, C, colAt, val_blowPos, if_true, lt_irrefl, if_false, Nat.sub_zero, add_zero,
        if_neg h0L]
      rcases hadj with h | h
      · rw [← h, if_pos (Fin.lt_def.2 (by omega)), Nat.mul_add, Nat.mul_one]
        omega
      · rw [← h, if_neg (fun hh => absurd (Fin.lt_def.1 hh) (by omega)), Nat.mul_add, Nat.mul_one]
        omega
    exact_mod_cast hcard.trans hwidth
  · rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)

/-- The rectangles paired with each other. -/
private theorem abs_boxes_boxes_le (cp rp : Equiv.Perm (Fin (L + 1))) (π : Equiv.Perm (Fin n))
    (b : Fin n) :
    |boxes cp rp π b (fun p => boxes cp rp π b (aboveRight p))| ≤ 16 * (n : ℤ) ^ 2 := by
  have hbound : ∀ {F : Fin (n * L + 1) × Fin (n * L + 1) → ℤ} {c : ℤ}, 0 ≤ c →
      (∀ p, |F p| ≤ c) → |boxes cp rp π b F| ≤ (n : ℤ) * (4 * c) := by
    intro F c hc hF
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (4 * c) fun k _ => ?_).trans ?_
    · rw [abs_le]
      constructor <;> linarith [abs_le.1 (hF (colAt cp b 0, rowAt rp (π k) 0)),
        abs_le.1 (hF (colAt cp k (Fin.last L), rowAt rp b (Fin.last L))),
        abs_le.1 (hF (colAt cp b 0, rowAt rp b (Fin.last L))),
        abs_le.1 (hF (colAt cp k (Fin.last L), rowAt rp (π k) 0))]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
  refine (hbound (c := (n : ℤ) * 4) (by positivity) fun p => ?_).trans (by nlinarith)
  refine (hbound (c := 1) zero_le_one fun p' => ?_).trans (by linarith)
  unfold aboveRight
  split_ifs <;> norm_num

/-- **The weight of a blown grid at `2 / n`.** -/
theorem exists_blownGrid_hasWeightClass (hn : 2 ≤ n) (hL : 2 ≤ L)
    (cp rp : Equiv.Perm (Fin (L + 1)))
    (hadj : (cp 0 : ℕ) + 1 = cp (Fin.last L) ∨ (cp (Fin.last L) : ℕ) + 1 = cp 0)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ k k', π.SameCycle k k') (b : Fin n) :
    ∃ G : Diagram (n * L + 1),
      (∀ k i, G.O (colAt cp k i) = rowAt rp k (i - 1)) ∧
      (∀ k i, G.X (colAt cp k i) = if i = 0 then rowAt rp (π b) 0
        else if i = Fin.last L ∧ k ≠ b then rowAt rp (π k) 0 else rowAt rp k i) ∧
      (∀ c c', G.comp c = G.comp c') ∧
      ∀ μ, G.HasWeightClass μ (2 / (n : ℝ))
        ((25 * (n : ℝ) - ((n : ℝ) - 1) * (blownFraming cp rp : ℝ)) / 2) := by
  classical
  obtain ⟨G, hO, hX, hcomp⟩ := exists_blownGrid (by omega) hL cp rp π b
  obtain ⟨σ, hσ, v, hv, hne, hbd⟩ := exists_blownBundle (by omega : 0 < n) (by omega) cp rp
  refine ⟨G, hO, hX, hcomp hπ, fun μ => ?_⟩
  set E := boxes cp rp π b
  set D := strandDiff cp rp (n := n)
  have h0L : (Fin.last L : Fin (L + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hlast : ∀ k k' : Fin n, rowAt rp k (Fin.last L) = rowAt rp k' (Fin.last L) := fun k k' =>
    blowPos_self rp _ _ _
  have hzero : ∀ k k' : Fin n, colAt cp k 0 = colAt cp k' 0 := fun k k' => blowPos_self cp 0 k k'
  have hz1 : (0 : Fin (L + 1)) - 1 = Fin.last L := by
    ext
    simp
  -- the bundle and the closed grid against the `O`s
  have hS : ∀ k F, markSum (σ k) F = markSum G.O F + D k F := by
    intro k F
    rw [← sub_eq_iff_eq_add']
    simp only [markSum, ← Finset.sum_sub_distrib]
    rw [sum_colAt cp k]
    simp only [hσ, hO, true_or, if_true]
    rw [Finset.sum_eq_single k]
    · show _ = ∑ i, _
      rw [← Finset.add_sum_erase _ (fun i => F (colAt cp k i, rowAt rp k i) -
        F (colAt cp k i, rowAt rp k (i - 1))) (Finset.mem_univ (0 : Fin (L + 1)))]
      simp
    · intro l _ hl
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg (not_or.2 ⟨(Finset.mem_erase.1 hi).1, hl⟩), sub_self]
    · simp
  have hXS : ∀ F, markSum G.X F + E F = markSum G.O F + ∑ k, D k F := by
    intro F
    rw [← sub_eq_iff_eq_add', add_sub_right_comm]
    simp only [markSum, ← Finset.sum_sub_distrib]
    rw [sum_colAt cp b]
    simp only [hX, hO, if_true, hz1]
    set V := colAt cp b (0 : Fin (L + 1))
    set R := rowAt rp b (Fin.last L)
    have hDk : ∀ k, D k F = (F (V, rowAt rp k 0) - F (V, R)) + ∑ i ∈ univ.erase 0,
        (F (colAt cp k i, rowAt rp k i) - F (colAt cp k i, rowAt rp k (i - 1))) := fun k => by
      show ∑ i, _ = _
      rw [← Finset.add_sum_erase _ (fun i => F (colAt cp k i, rowAt rp k i) -
        F (colAt cp k i, rowAt rp k (i - 1))) (Finset.mem_univ (0 : Fin (L + 1))), hz1,
        hzero k b, hlast k b]
    have hend : ∀ k, (∑ i ∈ univ.erase 0,
        (F (colAt cp k i, if i = 0 then rowAt rp (π b) 0
          else if i = Fin.last L ∧ k ≠ b then rowAt rp (π k) 0 else rowAt rp k i) -
          F (colAt cp k i, rowAt rp k (i - 1)))) +
        (if k = b then 0 else F (colAt cp k (Fin.last L), R) -
          F (colAt cp k (Fin.last L), rowAt rp (π k) 0)) =
        ∑ i ∈ univ.erase 0,
          (F (colAt cp k i, rowAt rp k i) - F (colAt cp k i, rowAt rp k (i - 1))) := fun k => by
      by_cases hk : k = b
      · rw [if_pos hk, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.mem_erase.1 hi).1, if_neg (fun h => h.2 hk)]
      · rw [if_neg hk, ← Finset.add_sum_erase _ _
          (Finset.mem_erase.2 ⟨h0L, Finset.mem_univ (Fin.last L)⟩),
          ← Finset.add_sum_erase _ (fun i => F (colAt cp k i, rowAt rp k i) -
            F (colAt cp k i, rowAt rp k (i - 1)))
            (Finset.mem_erase.2 ⟨h0L, Finset.mem_univ (Fin.last L)⟩)]
        have h1 : ∀ i ∈ (univ.erase (0 : Fin (L + 1))).erase (Fin.last L),
            (F (colAt cp k i, if i = 0 then rowAt rp (π b) 0
              else if i = Fin.last L ∧ k ≠ b then rowAt rp (π k) 0 else rowAt rp k i) -
              F (colAt cp k i, rowAt rp k (i - 1))) =
            F (colAt cp k i, rowAt rp k i) - F (colAt cp k i, rowAt rp k (i - 1)) :=
          fun i hi => by
            simp only [Finset.mem_erase] at hi
            rw [if_neg hi.2.1, if_neg (fun h => hi.1 h.1)]
        rw [Finset.sum_congr rfl h1, if_neg h0L, if_pos ⟨rfl, hk⟩, hlast k b]
        ring
    simp only [hDk, Finset.sum_add_distrib, ← hend, Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ (fun k => if k = b then (0 : ℤ) else
      F (colAt cp k (Fin.last L), R) - F (colAt cp k (Fin.last L), rowAt rp (π k) 0))
      (Finset.mem_univ b), if_pos rfl,
      Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.1 hk).1,
      ← Equiv.sum_comp π (fun k => F (V, rowAt rp k 0)),
      ← Finset.add_sum_erase _ (fun k => F (V, rowAt rp (π k) 0)) (Finset.mem_univ b)]
    simp only [E, boxes, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  -- linearity
  have hDadd : ∀ k F F', D k (fun p => F p + F' p) = D k F + D k F' := fun k F F' => by
    simp only [D, strandDiff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hEadd : ∀ F F', E (fun p => F p + F' p) = E F + E F' := fun F F' => by
    simp only [E, boxes, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDsum : ∀ k (F : Fin n → _ → ℤ), D k (fun p => ∑ l, F l p) = ∑ l, D k (F l) := fun k F => by
    simp only [D, strandDiff]
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib]
  set qO := fun p => markSum G.O (aboveRight p)
  set qD : Fin n → _ → ℤ := fun k p => D k (aboveRight p)
  set qX := fun p => markSum G.X (aboveRight p)
  set qE := fun p => E (aboveRight p)
  set c : Fin n → ℤ := fun k => ∑ l ∈ univ.erase k, if k < l then 1 else 0
  have hoff : ∀ k, ∑ l, D k (qD l) =
      D k (qD k) + (((n : ℤ) - 1) * blownFraming cp rp - c k) := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_congr rfl fun l _ => (strandDiff_strandDiff (by omega) cp rp k l :
        D k (qD l) = blownFraming cp rp - if k < l then 1 else 0),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_one]
  have hc : ∑ k, c k ≤ (n : ℤ) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (n : ℤ) fun k _ => ?_).trans_eq (by simp [sq])
    refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => by split_ifs <;> norm_num).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le n 1
  -- the difference
  have hdiff : ∀ x : Equiv.Perm (Fin (n * L + 1)),
      ∑ k, maslovSum (σ k) x - ((n : ℤ) - 1) * maslovSum G.O x - maslovSum G.X x =
        E (stateMark x) + E qX + markSum G.X qE + E qE -
          ((n : ℤ) * ((n : ℤ) - 1) * blownFraming cp rp - ∑ k, c k) := by
    intro x
    simp only [maslovSum_eq_markSum, hS, markSum_add, hDadd, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hQX : markSum G.X qX + markSum G.X qE + E qX + E qE = markSum G.O qO +
        ∑ k, markSum G.O (qD k) + ∑ k, D k qO + ∑ k, D k (qD k) +
          ((n : ℤ) * ((n : ℤ) - 1) * blownFraming cp rp - ∑ k, c k) := by
      have e1 : (fun p => qX p + qE p) = fun p => qO p + ∑ k, qD k p := funext fun p => hXS _
      have e2 := hXS (fun p => qX p + qE p)
      rw [markSum_add, hEadd] at e2
      rw [e1, markSum_add] at e2
      simp only [hDadd, hDsum, Finset.sum_add_distrib, hoff, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
      rw [show markSum G.O (fun p => ∑ k, qD k p) = ∑ k, markSum G.O (qD k) from
        Finset.sum_comm] at e2
      linarith
    have h2 := hXS (stateMark x)
    simp only [qO, qD, qX, qE] at hQX ⊢
    linarith
  -- the bound on the four small terms
  have hsmall : ∀ x : Equiv.Perm (Fin (n * L + 1)),
      E (stateMark x) + E qX + markSum G.X qE + E qE ≤ 24 * (n : ℤ) ^ 2 := by
    intro x
    have h1 := abs_boxes_le cp rp π b hadj (fun c i => i ≤ c) (fun r i => x i ≤ r)
      (fun c c' i h h' => by simp only [Fin.le_def] at h h'; omega)
    have h2 := abs_boxes_le cp rp π b hadj (fun c i => c < i) (fun r i => r < x i)
      (fun c c' i h h' => by simp only [Fin.lt_def] at h h'; omega)
    have h3 := abs_boxes_le cp rp π b hadj (fun c i => c < i) (fun r i => r < G.X i)
      (fun c c' i h h' => by simp only [Fin.lt_def] at h h'; omega)
    have h4 := abs_boxes_le cp rp π b hadj (fun c i => i < c) (fun r i => G.X i < r)
      (fun c c' i h h' => by simp only [Fin.lt_def] at h h'; omega)
    have h5 : markSum G.X qE = E (fun p => ∑ i, if i < p.1 ∧ G.X i < p.2 then 1 else 0) := by
      simp only [markSum, qE, E, boxes]
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rfl
    have h6 : E (stateMark x) + E (fun p => ∑ i, if i ≤ p.1 ∧ x i ≤ p.2 then 1 else 0) +
        E (fun p => ∑ i, if p.1 < i ∧ p.2 < x i then 1 else 0) = 0 := by
      rw [← hEadd, ← hEadd]
      simp only [E, boxes, stateMark]
      refine Finset.sum_eq_zero fun k _ => by ring
    have h7 := abs_boxes_boxes_le cp rp π b
    have h8 : (0 : ℤ) ≤ n := by positivity
    have hqX : E qX = boxes cp rp π b (fun p => ∑ i, if p.1 < i ∧ p.2 < G.X i then 1 else 0) := rfl
    rw [h5, hqX]
    have hEE : E qE = boxes cp rp π b (fun p => boxes cp rp π b (aboveRight p)) := rfl
    rw [abs_le] at h1 h2 h3 h4 h7
    rw [hEE]
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show ((25 * (n : ℝ) - ((n : ℝ) - 1) * (blownFraming cp rp : ℝ)) / 2) =
    -(((n : ℝ) - 1) * (blownFraming cp rp : ℝ) - 25 * n) / 2 by ring]
  refine G.hasWeightClass_of_cycle (hcomp hπ) μ
    ⟨by positivity, by rw [div_le_one hn0]; exact hn2⟩ hv hne fun z hz => ?_
  have h1 := hbd z hz
  have h2 := hdiff z
  have h3 := hsmall z
  have h4 := G.two_mul_totalAlexander_add z
  have hcard : Fintype.card G.Component = 1 := by
    refine Fintype.card_eq_one_iff.2 ⟨G.comp 0, fun c => ?_⟩
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    exact hcomp hπ i 0
  rw [hcard] at h4
  rw [G.maslov_eq_maslovSum]
  have h5 : (n : ℤ) * ((n : ℤ) - 1) * blownFraming cp rp - 25 * (n : ℤ) ^ 2 ≤
      (n : ℤ) * (maslovSum G.O z + 1) - 2 * G.totalAlexander z := by
    push_cast at h4 h1
    nlinarith
  have h6 : ((n : ℝ) * ((n : ℝ) - 1) * (blownFraming cp rp : ℝ) - 25 * (n : ℝ) ^ 2) ≤
      (n : ℝ) * ((maslovSum G.O z : ℝ) + 1) - 2 * (G.totalAlexander z : ℝ) := by exact_mod_cast h5
  push_cast
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right (a := (n : ℝ)) ?_ hn0
  have h7 : (n : ℝ) * (2 / n) = 2 := by field_simp
  rw [show ∀ M A c : ℝ, (n : ℝ) * (M - 2 / n * A - c) = n * M - n * (2 / n) * A - n * c from
    fun M A c => by ring, h7]
  linarith

end Grid
