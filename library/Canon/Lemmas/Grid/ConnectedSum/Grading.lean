/-
The gradings of the strip states of a corner sum.
-/
import Canon.Lemmas.Grid.ConnectedSum.CornerSum

/-!
# The gradings of strip states

For a corner sum the Maslov grading of a strip state is the sum of those of the two states, and so
is, for diagrams of knots, the total Alexander function.

## Main results

* `Grid.Diagram.IsCornerSum.maslov_glue`, `Grid.Diagram.IsCornerSum.totalAlexander_glue`.
-/

open Fin Finset

namespace Grid

open Diagram

variable {o k : ℕ} [NeZero k]

omit [NeZero k] in
/-- Pairs of indices with one of them prescribed, with signs. -/
theorem sum_lt_step {n : ℕ} (a : Fin n) :
    ∑ i : Fin n, ∑ l : Fin n, (if i < l then
      (if l = a then 1 else 0) - (if i = a then 1 else 0) else 0 : ℤ) = 2 * (a : ℕ) - n + 1 := by
  have h : ∀ i l : Fin n, (if i < l then
      (if l = a then 1 else 0) - (if i = a then 1 else 0) else 0 : ℤ) =
      (if l = a then (if i < a then 1 else 0) else 0) -
        if i = a then (if a < l then 1 else 0) else 0 := fun i l => by
    by_cases h1 : l = a <;> by_cases h2 : i = a <;> simp_all
    all_goals split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.natCast_card_filter, ← Finset.natCast_card_filter, Finset.filter_gt_eq_Iio,
    Finset.filter_lt_eq_Ioi, Fin.card_Iio, Fin.card_Ioi]
  omega

omit [NeZero k] in
/-- A pair count as a double sum. -/
theorem pairCount_self {n : ℕ} (z : Equiv.Perm (Fin n)) :
    (pairCount (statePointsB z) (statePointsB z) : ℤ) =
      ∑ i, ∑ l, if i < l ∧ z i < z l then 1 else 0 :=
  pairCount_statePoints_statePoints z z

omit [NeZero k] in
/-- A pair count with marks as a sum of counts. -/
theorem pairCount_marks {n : ℕ} (z σ : Equiv.Perm (Fin n)) :
    (pairCount (statePointsB z) (markPoints σ univ) : ℤ) = ∑ i, swCount z i (σ i) := by
  rw [pairCount_statePoints_markPoints, Finset.sum_comm]
  rfl

omit [NeZero k] in
/-- Marks pair as states do. -/
theorem pairCount_markPoints_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (pairCount (markPoints σ univ) (markPoints σ univ) : ℤ) =
      pairCount (statePointsB σ) (statePointsB σ) := by
  rw [pairCount_markPoints_markPoints, pairCount_self]

/-- The order of corner lines. -/
theorem cornerLine_lt_iff (u v : Fin k) :
    (cornerLine u : Fin (o + 1 + k)) < cornerLine v ↔ u ≠ 0 ∧ (v = 0 ∨ u < v) := by
  rw [Fin.lt_def, val_cornerLine, val_cornerLine]
  have := u.isLt
  have := v.isLt
  split_ifs with h1 h2 h2
  · simp [h1]
  · simp only [h1, ne_eq, not_true, false_and, iff_false]
    omega
  · simp only [ne_eq, h1, not_false_eq_true, h2, true_or, and_self, iff_true]
    omega
  · simp only [ne_eq, h1, not_false_eq_true, h2, false_or, true_and, Fin.lt_def]
    omega

/-- The pairs of a permutation in the order of the corner lines. -/
theorem sum_lt_cornerLine (y : Equiv.Perm (Fin k)) :
    ∑ c, ∑ d, (if c < d ∧ (cornerLine (y c) : Fin (o + 1 + k)) < cornerLine (y d)
      then 1 else 0 : ℤ) =
      pairCount (statePointsB y) (statePointsB y) + 2 * (y.symm 0 : ℕ) - k + 1 := by
  have hs := sum_lt_step (y.symm 0)
  have h : ∀ c d, (if c < d ∧ (cornerLine (y c) : Fin (o + 1 + k)) < cornerLine (y d)
      then 1 else 0 : ℤ) = (if c < d ∧ y c < y d then 1 else 0) + if c < d then
      (if d = y.symm 0 then 1 else 0) - (if c = y.symm 0 then 1 else 0) else 0 := fun c d => by
    by_cases hcd : c < d
    · have hne : y c ≠ y d := fun e => hcd.ne (y.injective e)
      simp only [cornerLine_lt_iff, hcd, true_and, if_true, Equiv.eq_symm_apply]
      rcases eq_or_ne (y c) 0 with h1 | h1
      · simp only [h1, ne_eq, not_true, false_and, if_false]
        have h2 : y d ≠ 0 := fun e => hne (h1.trans e.symm)
        simp [h2, Fin.pos_iff_ne_zero]
      · rcases eq_or_ne (y d) 0 with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2]
    · simp [hcd]
  simp only [h, Finset.sum_add_distrib, hs, pairCount_self]
  ring

variable {σ : Bool} {x : Equiv.Perm (Fin (o + 1))} {y : Equiv.Perm (Fin k)}

omit [NeZero k] in
/-- The order of the first lines. -/
theorem castAdd_lt_castAdd_iff (i l : Fin (o + 1)) : castAdd k i < castAdd k l ↔ i < l :=
  Iff.rfl

omit [NeZero k] in
/-- The first lines are before the others. -/
theorem castAdd_lt_cornerLine (i : Fin (o + 1)) (c : Fin k) : castAdd k i < cornerLine c :=
  castAdd_lt_natAdd _ _

omit [NeZero k] in
/-- The others are not before the first. -/
theorem not_cornerLine_lt_castAdd (c : Fin k) (i : Fin (o + 1)) :
    ¬ cornerLine c < castAdd k i :=
  (castAdd_lt_natAdd _ _).le.not_gt

/-- The pairs of a strip state. -/
theorem pairCount_glue :
    (pairCount (statePointsB (glue true x y)) (statePointsB (glue true x y)) : ℤ) =
      pairCount (statePointsB x) (statePointsB x) + pairCount (statePointsB y) (statePointsB y) +
        2 * (x.symm 0 : ℕ) + 2 * (y.symm 0 : ℕ) + (o : ℤ) * (k - 1) - o - k + 1 := by
  rw [pairCount_self, sum_lines]
  simp only [sum_lines (o := o) (k := k) (fun l => if castAdd k _ < l ∧ _ then (1 : ℤ) else 0),
    sum_lines (o := o) (k := k) (fun l => if cornerLine _ < l ∧ _ then (1 : ℤ) else 0),
    Finset.sum_add_distrib, not_cornerLine_lt_castAdd, false_and, if_false, Finset.sum_const_zero,
    zero_add, castAdd_lt_castAdd_iff, castAdd_lt_cornerLine, true_and]
  have h1 : ∑ i, ∑ l, (if i < l ∧ glue true x y (castAdd k i) < glue true x y (castAdd k l)
      then 1 else 0 : ℤ) = pairCount (statePointsB x) (statePointsB x) +
        (2 * (x.symm 0 : ℕ) - (o + 1 : ℕ) + 1) := by
    rw [pairCount_self, ← sum_lt_step, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i < l
    · simp only [glue_castAdd, true_and, hil, if_true, Equiv.eq_symm_apply]
      have hne : x i ≠ x l := fun e => hil.ne (x.injective e)
      rcases eq_or_ne (x i) 0 with h1 | h1
      · have h2 : x l ≠ 0 := fun e => hne (h1.trans e.symm)
        simp [h1, h2, not_cornerLine_lt_castAdd, Fin.pos_iff_ne_zero]
      · rcases eq_or_ne (x l) 0 with h2 | h2
        · simp [h1, h2, castAdd_lt_cornerLine]
        · simp [h1, h2, castAdd_lt_castAdd_iff]
    · simp [hil]
  have h2 : ∀ i, ∑ d, (if glue true x y (castAdd k i) < glue true x y (cornerLine d)
      then 1 else 0 : ℤ) = (if i = x.symm 0 then
        (∑ d, if 0 < d ∧ (cornerLine (y 0) : Fin (o + 1 + k)) < cornerLine (y d) then 1 else 0) -
          ((k : ℤ) - 1) else 0) + ((k : ℤ) - 1) := fun i => by
    have hk : ((k : ℤ) - 1) = ∑ d : Fin k, ((1 : ℤ) - if d = 0 then 1 else 0) := by
      simp [Finset.sum_sub_distrib]
    rw [hk]
    by_cases hi : i = x.symm 0
    · rw [if_pos hi, sub_add_cancel]
      refine Finset.sum_congr rfl fun d _ => if_congr ?_ rfl rfl
      simp only [glue_castAdd, glue_cornerLine, true_and, hi, Equiv.apply_symm_apply, if_true]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [not_cornerLine_lt_castAdd]
      · simp [hd, Fin.pos_iff_ne_zero]
    · rw [if_neg hi, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      have : x i ≠ 0 := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      rcases eq_or_ne d 0 with rfl | hd
      · simp [glue_castAdd, glue_cornerLine, this, castAdd_lt_castAdd_iff]
      · simp [glue_castAdd, glue_cornerLine, this, hd, castAdd_lt_cornerLine]
  have h3 : ∑ c, ∑ d, (if (cornerLine c : Fin (o + 1 + k)) < cornerLine d ∧
      glue true x y (cornerLine c) < glue true x y (cornerLine d) then 1 else 0 : ℤ) +
      ∑ d, (if 0 < d ∧ (cornerLine (y 0) : Fin (o + 1 + k)) < cornerLine (y d) then 1 else 0) =
      ∑ c, ∑ d, (if c < d ∧ (cornerLine (y c) : Fin (o + 1 + k)) < cornerLine (y d)
        then 1 else 0) := by
    rw [show (∑ d, (if 0 < d ∧ (cornerLine (y 0) : Fin (o + 1 + k)) < cornerLine (y d)
        then 1 else 0 : ℤ)) = ∑ c, if c = 0 then (∑ d, if 0 < d ∧
          (cornerLine (y c) : Fin (o + 1 + k)) < cornerLine (y d) then 1 else 0) else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [if_true]
      rw [Finset.sum_eq_zero fun d _ => if_neg fun h => ((cornerLine_lt_iff 0 d).1 h.1).1 rfl,
        zero_add]
    · simp only [if_neg hc, add_zero]
      refine Finset.sum_congr rfl fun d _ => if_congr ?_ rfl rfl
      simp only [glue_cornerLine, true_and, hc, if_false]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [not_cornerLine_lt_castAdd]
      · simp [cornerLine_lt_iff, hc, hd]
  rw [h1]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 := sum_lt_cornerLine (o := o) y
  push_cast
  linarith

/-- The pairs of a strip state with marks in the blocks, the last line excepted. -/
theorem sum_swCount_glue (a : Equiv.Perm (Fin (o + 1))) (b : Equiv.Perm (Fin k)) :
    ∑ i, swCount (glue true x y) (castAdd k i) (castAdd k (a i)) +
        ∑ c, swCount (glue true x y) (blockLine c) (blockLine (b c)) =
      pairCount (statePointsB x) (markPoints a univ) +
        pairCount (statePointsB y) (markPoints b univ) +
        (x.symm 0 : ℕ) + (y.symm 0 : ℕ) - (o + 1) - k + (o : ℤ) * k := by
  have hcount : ∀ (n : ℕ) (u : Fin n), ∑ c : Fin n, (if u ≤ c then (1 : ℤ) else 0) =
      n - (u : ℕ) := fun n u => by
    rw [← Finset.natCast_card_filter, Finset.filter_le_eq_Ici, Fin.card_Ici]
    omega
  simp only [swCount_glue_left, swCount_glue_right, true_and, if_true, add_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pairCount_marks, hcount]
  push_cast
  ring

omit [NeZero k] in
/-- The Maslov grading by pair counts. -/
theorem maslov_eq_pairCount {n : ℕ} (G : Diagram n) (z : Equiv.Perm (Fin n)) :
    G.maslov z = (pairCount (statePointsB z) (statePointsB z) : ℤ)
      - 2 * pairCount (statePointsB z) (markPoints G.O univ) + n +
        pairCount (markPoints G.O univ) (markPoints G.O univ) + 1 := by
  have := pairCount_markPoints_univ_statePoints z G.O
  unfold Diagram.maslov symPairCount
  linarith

omit [NeZero k] in
/-- Twice the Alexander function of a knot diagram by pair counts. -/
theorem two_mul_totalAlexander {n : ℕ} (G : Diagram n) (hG : Fintype.card G.Component = 1)
    (z : Equiv.Perm (Fin n)) :
    2 * G.totalAlexander z = 2 * (pairCount (statePointsB z) (markPoints G.X univ) : ℤ) -
      pairCount (statePointsB z) (statePointsB z) -
      pairCount (markPoints G.X univ) (markPoints G.X univ) + G.maslov z - 2 * n := by
  have h := G.totalAlexander_cast z
  rw [G.sum_alexander, hG] at h
  apply Int.cast_injective (α := ℚ)
  rw [maslov_eq_pairCount]
  push_cast
  push_cast at h
  linarith

namespace Diagram

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- The pairs of a strip state with the `O`s. -/
theorem IsCornerSum.pairCount_glue_O :
    (pairCount (statePointsB (glue true x y)) (markPoints G.O univ) : ℤ) =
      pairCount (statePointsB x) (markPoints G₁.O univ) +
        pairCount (statePointsB y) (markPoints G₂.O univ) +
        (x.symm 0 : ℕ) + (y.symm 0 : ℕ) + (o : ℤ) * k - o := by
  rw [pairCount_marks, sum_lines]
  have h : ∑ c, swCount (glue true x y) (cornerLine c) (G.O (cornerLine c)) =
      ∑ c, swCount (glue true x y) (blockLine c) (blockLine (G₂.O c)) + ((k : ℤ) + 1) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single (0 : Fin k)]
    · rw [hG.O_cornerLine, hG.O_zero, swCount_eq_of_last le_cornerLine_zero, blockLine_zero,
        swCount_glue_castAdd_last]
      simp only [le_cornerLine_zero, Fin.le_last, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · intro c hc
      have hOc : G₂.O c ≠ 0 := fun e => hc (G₂.O.injective (e.trans hG.O_zero.symm))
      rw [hG.O_cornerLine, blockLine_eq_cornerLine hc, blockLine_eq_cornerLine hOc, sub_self]
  simp only [hG.O_castAdd, h]
  have := sum_swCount_glue (x := x) (y := y) G₁.O G₂.O
  linarith

/-- The pairs of the `O`s. -/
theorem IsCornerSum.pairCount_O :
    (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) =
      pairCount (markPoints G₁.O univ) (markPoints G₁.O univ) +
        pairCount (markPoints G₂.O univ) (markPoints G₂.O univ) + ((o : ℤ) + 1) * k := by
  simp only [pairCount_markPoints_self, pairCount_self]
  rw [sum_lines]
  simp only [sum_lines (o := o) (k := k) (fun l => if castAdd k _ < l ∧ _ then (1 : ℤ) else 0),
    sum_lines (o := o) (k := k) (fun l => if cornerLine _ < l ∧ _ then (1 : ℤ) else 0),
    Finset.sum_add_distrib, not_cornerLine_lt_castAdd, if_false, Finset.sum_const_zero,
    zero_add, castAdd_lt_castAdd_iff, castAdd_lt_cornerLine, hG.O_castAdd, hG.O_cornerLine,
    and_self, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have h : ∑ c, ∑ d, (if (cornerLine c : Fin (o + 1 + k)) < cornerLine d ∧
      (cornerLine (G₂.O c) : Fin (o + 1 + k)) < cornerLine (G₂.O d) then 1 else 0 : ℤ) =
      ∑ c, ∑ d, (if c < d ∧ G₂.O c < G₂.O d then 1 else 0) + (∑ c : Fin k, ∑ d : Fin k,
        if c < d then
          (if d = 0 then 1 else 0) - (if c = 0 then 1 else 0) else 0) + ((k : ℤ) - 1) := by
    rw [show ((k : ℤ) - 1) = ∑ c : Fin k, ∑ d : Fin k, if d = 0 then
      (if c = 0 then 0 else 1 : ℤ) else 0 by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)), if_pos rfl,
          Finset.sum_congr rfl fun d hd => if_neg (Finset.mem_erase.1 hd).1]
        simp [Nat.cast_sub (NeZero.pos k)],
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hO : ∀ u, G₂.O u = 0 ↔ u = 0 := fun u =>
      ⟨fun e => G₂.O.injective (e.trans hG.O_zero.symm), fun e => e ▸ hG.O_zero⟩
    simp only [cornerLine_lt_iff, ne_eq, hO]
    rcases eq_or_ne c 0 with rfl | hc <;> rcases eq_or_ne d 0 with rfl | hd <;>
      simp_all [Fin.pos_iff_ne_zero, hG.O_zero]
  rw [h, sum_lt_step]
  push_cast
  simp
  ring

/-- **The Maslov grading of a strip state is the sum.** -/
theorem IsCornerSum.maslov_glue :
    G.maslov (glue true x y) = G₁.maslov x + G₂.maslov y := by
  simp only [maslov_eq_pairCount, pairCount_glue, hG.pairCount_glue_O, hG.pairCount_O]
  push_cast
  ring

/-- The pairs of a strip state with the `X`s. -/
theorem IsCornerSum.pairCount_glue_X :
    (pairCount (statePointsB (glue true x y)) (markPoints G.X univ) : ℤ) =
      pairCount (statePointsB x) (markPoints G₁.X univ) +
        pairCount (statePointsB y) (markPoints G₂.X univ) +
        (x.symm 0 : ℕ) + (y.symm 0 : ℕ) + (G₂.X.symm 0 : ℕ) + (o : ℤ) * k - o - k + 1 := by
  rw [pairCount_marks, sum_lines]
  set j := G₂.X.symm 0 with hj
  have hXj : G₂.X j = 0 := Equiv.apply_symm_apply _ _
  have hj0 : j ≠ 0 := fun e => hG.X_zero_ne (e ▸ hXj)
  set u := glue true x y
  set r := G₁.X (last o)
  have h1 : ∑ i, swCount u (castAdd k i) (G.X (castAdd k i)) -
      ∑ i, swCount u (castAdd k i) (castAdd k (G₁.X i)) =
      swCount u (blockLine 0) (blockLine (G₂.X 0)) -
        swCount u (castAdd k (last o)) (castAdd k r) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single (last o)]
    · rw [hG.X_castAdd, if_pos rfl, blockLine_zero, blockLine_eq_cornerLine hG.X_zero_ne]
    · intro i hi
      rw [hG.X_castAdd, if_neg hi, sub_self]
  have h2 : ∑ c, swCount u (cornerLine c) (G.X (cornerLine c)) -
      ∑ c, swCount u (blockLine c) (blockLine (G₂.X c)) =
      (swCount u (cornerLine 0) (castAdd k r) -
        swCount u (blockLine 0) (blockLine (G₂.X 0))) +
        (swCount u (blockLine j) (cornerLine 0) - swCount u (blockLine j) (blockLine 0)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add (0 : Fin k) j hj0.symm]
    · rw [hG.X_cornerLine, if_pos rfl, hG.X_cornerLine, if_neg hj0, hXj,
        blockLine_eq_cornerLine hj0]
    · rintro c ⟨hc, hcj⟩
      have hXc : G₂.X c ≠ 0 := fun e => hcj (G₂.X.injective (e.trans hXj.symm))
      rw [hG.X_cornerLine, if_neg hc, blockLine_eq_cornerLine hc, blockLine_eq_cornerLine hXc,
        sub_self]
  have h3 : swCount u (cornerLine 0) (castAdd k r) -
      swCount u (castAdd k (last o)) (castAdd k r) = 1 := by
    rw [swCount_eq_of_last le_cornerLine_zero, swCount_glue_castAdd_last, sum_lines]
    simp [castAdd_le_castAdd_iff, not_cornerLine_le_castAdd]
  have h4 : swCount u (blockLine j) (cornerLine 0) - swCount u (blockLine j) (blockLine 0) =
      (j : ℕ) + 1 := by
    rw [swCount_eq_of_last_row le_cornerLine_zero, blockLine_zero,
      swCount_glue_blockLine_castAdd, swCount_glue_castAdd_last]
    simp only [Fin.le_last, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [← Finset.natCast_card_filter, Finset.filter_ge_eq_Iic, Fin.card_Iic, val_blockLine]
    push_cast
    ring
  have := sum_swCount_glue (x := x) (y := y) G₁.X G₂.X
  linarith

/-- The pairs of the `X`s. -/
theorem IsCornerSum.pairCount_X :
    (pairCount (markPoints G.X univ) (markPoints G.X univ) : ℤ) =
      pairCount (markPoints G₁.X univ) (markPoints G₁.X univ) +
        pairCount (markPoints G₂.X univ) (markPoints G₂.X univ) +
        (o : ℤ) * k - k + 1 + 2 * (G₂.X.symm 0 : ℕ) := by
  simp only [pairCount_markPoints_self, pairCount_self]
  rw [sum_lines]
  simp only [sum_lines (o := o) (k := k) (fun l => if castAdd k _ < l ∧ _ then (1 : ℤ) else 0),
    sum_lines (o := o) (k := k) (fun l => if cornerLine _ < l ∧ _ then (1 : ℤ) else 0),
    Finset.sum_add_distrib, not_cornerLine_lt_castAdd, false_and, if_false, Finset.sum_const_zero,
    zero_add, castAdd_lt_castAdd_iff, castAdd_lt_cornerLine, true_and]
  set r := G₁.X (last o)
  have hr : ∑ i, (if i < last o then (if G₁.X i < r then (1 : ℤ) else 0) else 0) = (r : ℕ) := by
    have h : ∑ i, (if i < last o then (if G₁.X i < r then (1 : ℤ) else 0) else 0) =
        ∑ i, if G₁.X i < r then (1 : ℤ) else 0 := Finset.sum_congr rfl fun i _ => by
      rcases eq_or_ne i (last o) with rfl | h
      · simp [r]
      · simp [lt_of_le_of_ne (Fin.le_last i) h]
    rw [h, Equiv.sum_comp G₁.X (fun u => if u < r then (1 : ℤ) else 0),
      ← Finset.natCast_card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have h1 : ∑ i, ∑ l, (if i < l ∧ G.X (castAdd k i) < G.X (castAdd k l) then 1 else 0 : ℤ) =
      ∑ i, ∑ l, (if i < l ∧ G₁.X i < G₁.X l then 1 else 0) + ((o : ℤ) - (r : ℕ)) := by
    rw [← hr, show (o : ℤ) = ∑ i, (if i < last o then (1 : ℤ) else 0) by
      rw [← Finset.natCast_card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]; simp,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((if i < last o then (1 : ℤ) else 0) -
        if i < last o then (if G₁.X i < r then 1 else 0) else 0) = ∑ l, if l = last o then
      ((if i < l then (1 : ℤ) else 0) - if i < l ∧ G₁.X i < G₁.X l then 1 else 0) else 0 by
        simp [r, ite_and], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hG.X_castAdd]
    by_cases hil : i < l
    · have hi : i ≠ last o := fun e => absurd (e ▸ hil) (Fin.le_last l).not_gt
      rcases eq_or_ne l (last o) with rfl | hl
      · simp [hi, hil, castAdd_lt_cornerLine]
      · simp [hi, hl, hil, castAdd_lt_castAdd_iff]
    · simp [hil]
  have h2 : ∑ i, ∑ d, (if G.X (castAdd k i) < G.X (cornerLine d) then 1 else 0 : ℤ) =
      (∑ i, if i < last o then (if G₁.X i < r then (1 : ℤ) else 0) else 0) +
      (o : ℤ) * (k - 1) + ∑ d, if 0 < d ∧
        (cornerLine (G₂.X 0) : Fin (o + 1 + k)) < cornerLine (G₂.X d) then (1 : ℤ) else 0 := by
    rw [Fin.sum_univ_castSucc (n := o), Fin.sum_univ_castSucc (n := o)]
    simp only [lt_irrefl, if_false, add_zero, Fin.castSucc_lt_last, if_true]
    congr 1
    · rw [show (o : ℤ) * (k - 1) = ∑ _i : Fin o, ((k : ℤ) - 1) by simp [mul_sub],
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((if G₁.X i.castSucc < r then (1 : ℤ) else 0) + ((k : ℤ) - 1)) =
          ∑ d : Fin k, (if d = 0 then (if G₁.X i.castSucc < r then (1 : ℤ) else 0) else 1) by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)), if_pos rfl,
          Finset.sum_congr rfl fun d hd => if_neg (Finset.mem_erase.1 hd).1]
        simp [Nat.cast_sub (NeZero.pos k)]]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hG.X_castAdd, if_neg (Fin.castSucc_lt_last i).ne, hG.X_cornerLine]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [castAdd_lt_castAdd_iff, r]
      · simp [hd, castAdd_lt_cornerLine]
    · refine Finset.sum_congr rfl fun d _ => if_congr ?_ rfl rfl
      rw [hG.X_castAdd, if_pos rfl, hG.X_cornerLine]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [not_cornerLine_lt_castAdd]
      · simp [hd, Fin.pos_iff_ne_zero]
  have h3 : ∑ c, ∑ d, (if (cornerLine c : Fin (o + 1 + k)) < cornerLine d ∧
      G.X (cornerLine c) < G.X (cornerLine d) then 1 else 0 : ℤ) +
      ∑ d, (if 0 < d ∧ (cornerLine (G₂.X 0) : Fin (o + 1 + k)) < cornerLine (G₂.X d)
        then 1 else 0) =
      ∑ c, ∑ d, (if c < d ∧ (cornerLine (G₂.X c) : Fin (o + 1 + k)) < cornerLine (G₂.X d)
        then 1 else 0) := by
    rw [show (∑ d, (if 0 < d ∧ (cornerLine (G₂.X 0) : Fin (o + 1 + k)) < cornerLine (G₂.X d)
        then 1 else 0 : ℤ)) = ∑ c, if c = 0 then (∑ d, if 0 < d ∧
          (cornerLine (G₂.X c) : Fin (o + 1 + k)) < cornerLine (G₂.X d) then 1 else 0) else 0
        by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [if_true]
      rw [Finset.sum_eq_zero fun d _ => if_neg fun h => ((cornerLine_lt_iff 0 d).1 h.1).1 rfl,
        zero_add]
    · simp only [if_neg hc, add_zero]
      refine Finset.sum_congr rfl fun d _ => if_congr ?_ rfl rfl
      simp only [hG.X_cornerLine, if_neg hc]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [not_cornerLine_lt_castAdd]
      · simp [cornerLine_lt_iff, hc, hd]
  have h4 := sum_lt_cornerLine (o := o) G₂.X
  rw [pairCount_self] at h4
  linarith

/-- **The Alexander function of a strip state is the sum**, for knots. -/
theorem IsCornerSum.totalAlexander_glue (h : Fintype.card G.Component = 1)
    (h₁ : Fintype.card G₁.Component = 1) (h₂ : Fintype.card G₂.Component = 1) :
    G.totalAlexander (glue true x y) = G₁.totalAlexander x + G₂.totalAlexander y := by
  have e := two_mul_totalAlexander G h (glue true x y)
  have e1 := two_mul_totalAlexander G₁ h₁ x
  have e2 := two_mul_totalAlexander G₂ h₂ y
  rw [pairCount_glue, hG.pairCount_glue_X, hG.pairCount_X, hG.maslov_glue] at e
  push_cast at e e1 e2
  linarith

end Diagram

end Grid
