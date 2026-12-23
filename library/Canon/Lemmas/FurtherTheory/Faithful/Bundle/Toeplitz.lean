/-
The trace of a product of derivatives of a Toeplitz idempotent.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Convolution
import Mathlib.Algebra.Order.Group.Int

/-!
# Toeplitz idempotents

Let `q` be a polynomial of degree `M` with coefficients in a Banach algebra that has an absolutely
summable two-sided inverse `r` on the circle.  The polynomials of degree less than `M` that are
`q` times a series with negative exponents are the image of an idempotent matrix, whose derivatives
along two variations of `q` have a product with a trace that is computed from the logarithmic
derivatives of `q`.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.IsVariation`: a polynomial, its inverse and their derivatives.
* `FurtherTheory.Faithful.Wiener.column`: the columns of the derivative of the idempotent.
* `FurtherTheory.Faithful.Wiener.IsVariation.sum_trace`: the trace.
-/

open Finset

noncomputable section

namespace FurtherTheory.Faithful.Wiener

variable {𝔸 : Type*} [NormedRing 𝔸] {f g h : ℤ → 𝔸}

/-- The part with negative indices of the sequence `f` moved by `j`. -/
def negShift (f : ℤ → 𝔸) (j k : ℤ) : 𝔸 := if k < 0 then f (k - j) else 0

theorem negShift_of_neg {j k : ℤ} (hk : k < 0) : negShift f j k = f (k - j) := if_pos hk

theorem negShift_of_nonneg {j k : ℤ} (hk : 0 ≤ k) : negShift f j k = 0 := if_neg hk.not_gt

theorem summable_norm_negShift (hf : Summable fun k => ‖f k‖) (j : ℤ) :
    Summable fun k => ‖negShift f j k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [negShift]
      split_ifs
      · exact le_rfl
      · simp) ((Equiv.subRight j).summable_iff.2 hf)

/-- A sequence that vanishes outside the indices from `0` to `M`. -/
def IsPolynomial (M : ℕ) (q : ℤ → 𝔸) : Prop := ∀ k, k < 0 ∨ (M : ℤ) < k → q k = 0

theorem IsPolynomial.summable {M : ℕ} {q : ℤ → 𝔸} (hq : IsPolynomial M q) :
    Summable fun k => ‖q k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc 0 (M : ℤ)) fun k hk => by
    rw [hq k (by rw [Finset.mem_Icc, not_and_or] at hk; omega), norm_zero]

/-- Convolution with the sequence `1`. -/
theorem conv_single_zero (g : ℤ → 𝔸) : conv (Pi.single 0 1) g = g := by
  funext n
  rw [conv, tsum_eq_single n fun k hk => by
    rw [Pi.single_eq_of_ne (sub_ne_zero.2 hk.symm), zero_mul], sub_self, Pi.single_eq_same, one_mul]

theorem conv_shift (f g : ℤ → 𝔸) (n j : ℤ) :
    ∑' k, f (n - k) * g (k - j) = conv f g (n - j) := by
  rw [conv, ← (Equiv.addRight j).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, sub_sub, add_comm j]

/-- The negative part of a moved sequence, multiplied by a polynomial, at a negative index. -/
theorem IsPolynomial.conv_negShift_of_neg {M : ℕ} {q : ℤ → 𝔸} (hq : IsPolynomial M q)
    (r : ℤ → 𝔸) (j : ℤ) {i : ℤ} (hi : i < 0) :
    conv q (negShift r j) i = conv q r (i - j) := by
  rw [← conv_shift, conv]
  refine tsum_congr fun k => ?_
  by_cases hk : k < 0
  · rw [negShift_of_neg hk]
  · rw [hq (i - k) (Or.inl (by omega)), zero_mul, zero_mul]

/-- The negative part of a moved sequence, multiplied by a polynomial of degree `M`, at an index
that is at least `M`. -/
theorem IsPolynomial.conv_negShift_of_le {M : ℕ} {q : ℤ → 𝔸} (hq : IsPolynomial M q)
    (r : ℤ → 𝔸) (j : ℤ) {i : ℤ} (hi : (M : ℤ) ≤ i) : conv q (negShift r j) i = 0 := by
  rw [conv, ← tsum_zero]
  refine tsum_congr fun k => ?_
  by_cases hk : k < 0
  · rw [hq (i - k) (Or.inr (by omega)), zero_mul]
  · rw [negShift_of_nonneg (not_lt.1 hk), mul_zero]

/-- Convolution with the sequence `1` on the right. -/
theorem conv_single_zero_right (f : ℤ → 𝔸) : conv f (Pi.single 0 1) = f := by
  funext n
  rw [conv, tsum_eq_single 0 fun k hk => by rw [Pi.single_eq_of_ne hk, mul_zero], sub_zero,
    Pi.single_eq_same, mul_one]

/-- Convolution with the sum of two sequences. -/
theorem conv_add_right (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖)
    (hh : Summable fun k => ‖h k‖) [CompleteSpace 𝔸] : conv f (g + h) = conv f g + conv f h := by
  funext n
  rw [conv, Pi.add_apply, conv, conv, ← (summable_norm_conv_term hf hg n).of_norm.tsum_add
    (summable_norm_conv_term hf hh n).of_norm]
  simp only [Pi.add_apply, mul_add]

/-- The data of the inverse of a polynomial and of its derivative along two vectors. -/
structure IsVariation (M : ℕ) (q r dq dr : ℤ → 𝔸) : Prop where
  isPolynomial : IsPolynomial M q
  summable : Summable fun k => ‖r k‖
  conv_inv : conv q r = Pi.single 0 1
  inv_conv : conv r q = Pi.single 0 1
  isPolynomial' : IsPolynomial M dq
  summable' : Summable fun k => ‖dr k‖
  conv_add : conv dq r + conv q dr = 0
  add_conv : conv dr q + conv r dq = 0

/-- The columns of the derivative of the Toeplitz idempotent. -/
def column (q r dq dr : ℤ → 𝔸) (j : ℤ) : ℤ → 𝔸 :=
  conv dq (negShift r j) + conv q (negShift dr j)

namespace IsVariation

variable {M : ℕ} {q r dq dr : ℤ → 𝔸} (H : IsVariation M q r dq dr)

include H

/-- The columns vanish outside the indices from `0` to `M - 1`. -/
theorem column_eq_zero {j k : ℤ} (hk : k < 0 ∨ (M : ℤ) ≤ k) :
    column q r dq dr j k = 0 := by
  rcases hk with hk | hk
  · rw [column, Pi.add_apply, H.isPolynomial'.conv_negShift_of_neg r j hk,
      H.isPolynomial.conv_negShift_of_neg dr j hk]
    exact congrFun H.conv_add (k - j)
  · rw [column, Pi.add_apply, H.isPolynomial'.conv_negShift_of_le r j hk,
      H.isPolynomial.conv_negShift_of_le dr j hk, add_zero]

variable [CompleteSpace 𝔸]

/-- The derivative of the inverse. -/
theorem conv_conv_inv : conv (conv r dq) r = -dr := by
  have h : conv r dq = -conv dr q := eq_neg_of_add_eq_zero_right H.add_conv
  have h' : conv (-conv dr q) r = -conv (conv dr q) r := by
    funext n
    simp only [conv, Pi.neg_apply, neg_mul, tsum_neg]
  rw [h, h', conv_assoc H.summable' H.isPolynomial.summable H.summable, H.conv_inv,
    conv_single_zero_right]

/-- The inverse times a column. -/
theorem conv_column (j : ℤ) :
    conv r (column q r dq dr j) = conv (conv r dq) (negShift r j) + negShift dr j := by
  have h1 := summable_norm_negShift H.summable j
  have h2 := summable_norm_negShift H.summable' j
  rw [column, conv_add_right H.summable
      (summable_norm_conv H.isPolynomial'.summable h1)
      (summable_norm_conv H.isPolynomial.summable h2),
    ← conv_assoc H.summable H.isPolynomial'.summable h1,
    ← conv_assoc H.summable H.isPolynomial.summable h2, H.inv_conv, conv_single_zero]

end IsVariation

/-- A sum over all integers of terms that vanish outside the indices from `0` to `M - 1`. -/
theorem tsum_eq_sum_range {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {M : ℕ} {F : ℤ → E}
    (hF : ∀ k, k < 0 ∨ (M : ℤ) ≤ k → F k = 0) : ∑' k, F k = ∑ j ∈ range M, F j := by
  rw [tsum_eq_sum (s := (range M).map Nat.castEmbedding) fun k hk => hF k ?_, sum_map]
  · rfl
  · by_contra h
    push Not at h
    exact hk (mem_map.2 ⟨k.toNat, by rw [mem_range]; omega, by
      rw [Nat.castEmbedding_apply]; omega⟩)

namespace IsVariation

variable {M : ℕ} {q r dq dr dq' dr' : ℤ → 𝔸} (H : IsVariation M q r dq dr)
  (H' : IsVariation M q r dq' dr') [CompleteSpace 𝔸]

include H in
/-- The Toeplitz idempotent on a column. -/
theorem sum_mul_column (i : ℤ) {c : ℤ → 𝔸} (hc : ∀ k, k < 0 ∨ (M : ℤ) ≤ k → c k = 0) :
    ∑ j ∈ range M, conv q (negShift r j) i * c j = conv q (negShift (conv r c) 0) i := by
  have h1 : ∀ j ∈ range M, conv q (negShift r j) i * c j =
      ∑' l, q (i - l) * (negShift r j l * c j) := fun j _ => by
    rw [conv, ← (summable_norm_conv_term H.isPolynomial.summable
      (summable_norm_negShift H.summable j) i).of_norm.tsum_mul_right]
    exact tsum_congr fun l => mul_assoc _ _ _
  rw [sum_congr rfl h1, ← Summable.tsum_finsetSum, conv]
  · refine tsum_congr fun l => ?_
    rw [← mul_sum]
    by_cases hl : l < 0
    · rw [negShift_of_neg hl, sub_zero, conv,
        tsum_eq_sum_range fun k hk => by rw [hc k hk, mul_zero]]
      exact congrArg _ (sum_congr rfl fun j _ => by rw [negShift_of_neg hl])
    · rw [negShift_of_nonneg (not_lt.1 hl), sum_eq_zero fun j _ => by
        rw [negShift_of_nonneg (not_lt.1 hl), zero_mul]]
  · intro j _
    have := ((summable_norm_conv_term H.isPolynomial.summable
      (summable_norm_negShift H.summable j) i).of_norm.mul_right (c j))
    exact this.congr fun l => by rw [mul_assoc]

/-- The part with nonnegative indices of the sequence `f` moved by `j`. -/
def posShift (f : ℤ → 𝔸) (j k : ℤ) : 𝔸 := if 0 ≤ k then f (k - j) else 0

omit [CompleteSpace 𝔸] in
theorem summable_norm_posShift (hf : Summable fun k => ‖f k‖) (j : ℤ) :
    Summable fun k => ‖posShift f j k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [posShift]
      split_ifs
      · exact le_rfl
      · simp) ((Equiv.subRight j).summable_iff.2 hf)

omit [CompleteSpace 𝔸] in
theorem negShift_add_posShift (f : ℤ → 𝔸) (j k : ℤ) :
    negShift f j k + posShift f j k = f (k - j) := by
  by_cases hk : k < 0
  · rw [negShift_of_neg hk, posShift, if_neg hk.not_ge, add_zero]
  · rw [negShift_of_nonneg (not_lt.1 hk), posShift, if_pos (not_lt.1 hk), zero_add]

include H in
/-- The negative part of the inverse times a column. -/
theorem conv_column_of_neg (j : ℤ) {l : ℤ} (hl : l < 0) :
    conv r (column q r dq dr j) l = -conv (conv r dq) (posShift r j) l := by
  have ha := summable_norm_conv H.summable H.isPolynomial'.summable
  have h : dr (l - j) = -∑' p, conv r dq (l - p) * r (p - j) := by
    rw [conv_shift, H.conv_conv_inv, Pi.neg_apply, neg_neg]
  have h1 := (summable_norm_conv_term ha (summable_norm_negShift H.summable j) l).of_norm
  have h2 := (summable_norm_conv_term ha (summable_norm_posShift H.summable j) l).of_norm
  have h3 : ∑' p, conv r dq (l - p) * r (p - j) = conv (conv r dq) (negShift r j) l +
      conv (conv r dq) (posShift r j) l := by
    rw [conv.eq_1 (conv r dq), conv.eq_1 (conv r dq), ← h1.tsum_add h2]
    exact tsum_congr fun p => by rw [← mul_add, negShift_add_posShift]
  rw [H.conv_column, Pi.add_apply, negShift_of_neg hl, h, h3]
  abel

include H in
/-- The inverse times a column at the nonnegative indices. -/
theorem conv_column_of_nonneg (j : ℤ) {l : ℤ} (hl : 0 ≤ l) :
    conv r (column q r dq dr j) l = conv (conv r dq) (negShift r j) l := by
  rw [H.conv_column, Pi.add_apply, negShift_of_nonneg hl, add_zero]

include H in
/-- The idempotent times a column of its derivative. -/
theorem sum_mul_column_eq (i k : ℤ) :
    ∑ j ∈ range M, conv q (negShift r j) i * column q r dq dr k j =
      -∑' p, conv q (negShift (conv r dq) p) i * posShift r k p := by
  have ha := summable_norm_conv H.summable H.isPolynomial'.summable
  set a := conv r dq with haa
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, ‖a k‖ ≤ C :=
    ⟨∑' k, ‖a k‖, fun k => ha.le_tsum k fun _ _ => norm_nonneg _⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hn : ∀ p l, ‖negShift a p l‖ ≤ C := fun p l => by
    rw [negShift]
    split_ifs
    · exact hC _
    · simpa using hC0
  have hq : Summable fun l => ‖q (i - l)‖ :=
    (Equiv.subLeft i).summable_iff.2 H.isPolynomial.summable
  have hr := summable_norm_posShift H.summable k
  have hs : Summable fun x : ℤ × ℤ => q (i - x.1) * (negShift a x.2 x.1 * posShift r k x.2) := by
    refine Summable.of_norm_bounded (g := fun x : ℤ × ℤ => C * (‖q (i - x.1)‖ * ‖posShift r k x.2‖))
      ((hq.mul_of_nonneg hr (fun _ => norm_nonneg _) fun _ => norm_nonneg _).mul_left C)
      fun x => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hn _ _) (norm_nonneg _))) (norm_nonneg _)
  have h1 : ∀ l, q (i - l) * negShift (conv r (column q r dq dr k)) 0 l =
      -∑' p, q (i - l) * (negShift a p l * posShift r k p) := fun l => by
    have hl' : Summable fun p => negShift a p l * posShift r k p :=
      Summable.of_norm_bounded (hr.mul_left C) fun p => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hn _ _) (norm_nonneg _))
    rw [hl'.tsum_mul_left, ← mul_neg]
    congr 1
    by_cases hl : l < 0
    · rw [negShift_of_neg hl, sub_zero, H.conv_column_of_neg k hl, conv]
      exact congrArg _ (tsum_congr fun p => by rw [negShift_of_neg hl])
    · simp [negShift_of_nonneg (not_lt.1 hl)]
  have h2 : ∀ p, conv q (negShift a p) i * posShift r k p =
      ∑' l, q (i - l) * (negShift a p l * posShift r k p) := fun p => by
    rw [conv, ← (summable_norm_conv_term H.isPolynomial.summable
      (summable_norm_negShift ha p) i).of_norm.tsum_mul_right]
    exact tsum_congr fun l => mul_assoc _ _ _
  rw [H.sum_mul_column i fun l hl => H.column_eq_zero hl, conv, tsum_congr h1, tsum_neg,
    tsum_congr h2]
  exact congrArg _ (Summable.tsum_comm
    (f := fun l p => q (i - l) * (negShift a p l * posShift r k p)) hs).symm

include H in
/-- The inverse times the negative part of a moved variation, multiplied by the polynomial. -/
theorem sum_negShift_mul {p m : ℤ} (hp : 0 ≤ p) :
    ∑ i ∈ range M, negShift r i m * conv q (negShift (conv r dq) p) i =
      negShift (conv r dq) p m := by
  have ha := summable_norm_conv H.summable H.isPolynomial'.summable
  have h := congrFun (conv_assoc H.summable H.isPolynomial.summable
    (summable_norm_negShift ha p)) m
  rw [H.inv_conv, conv_single_zero] at h
  by_cases hm : m < 0
  · rw [h, conv, tsum_eq_sum_range]
    · exact sum_congr rfl fun i _ => by rw [negShift_of_neg hm]
    · rintro k (hk | hk)
      · rw [H.isPolynomial.conv_negShift_of_neg _ _ hk, ← congrFun (conv_assoc
          H.isPolynomial.summable H.summable H.isPolynomial'.summable) (k - p), H.conv_inv,
          conv_single_zero, H.isPolynomial' _ (Or.inl (by omega)), mul_zero]
      · rw [H.isPolynomial.conv_negShift_of_le _ _ hk, mul_zero]
  · rw [negShift_of_nonneg (not_lt.1 hm)]
    exact sum_eq_zero fun i _ => by rw [negShift_of_nonneg (not_lt.1 hm), zero_mul]

include H H' in
/-- The trace of the idempotent times the product of two of its derivatives. -/
theorem sum_trace {τ : 𝔸 →+ ℂ} (hτ : Continuous τ) (hτ' : ∀ a b, τ (a * b) = τ (b * a)) :
    ∑ i ∈ range M, ∑ k ∈ range M,
        τ ((∑ j ∈ range M, conv q (negShift r j) i * column q r dq dr k j) *
          column q r dq' dr' i k) =
      -∑' p : ℤ, ∑' m : ℤ, if 0 ≤ p ∧ m < 0 then
        τ (conv r dq' (p - m) * conv r dq (m - p)) else 0 := by
  have ha := summable_norm_conv H.summable H.isPolynomial'.summable
  have ha' := summable_norm_conv H'.summable H'.isPolynomial'.summable
  have hZ := fun p => summable_norm_conv H.isPolynomial.summable (summable_norm_negShift ha p)
  obtain ⟨C, hC⟩ : ∃ C, ∀ p (i : ℤ), ‖conv q (negShift (conv r dq) p) i‖ ≤ C := by
    refine ⟨(∑' l, ‖q l‖) * ∑' k, ‖conv r dq k‖, fun p i => ?_⟩
    have hq : Summable fun l => ‖q (i - l)‖ :=
      (Equiv.subLeft i).summable_iff.2 H.isPolynomial.summable
    have hn := summable_norm_conv_term H.isPolynomial.summable (summable_norm_negShift ha p) i
    have hi : ∑' l, ‖q l‖ = ∑' l, ‖q (i - l)‖ := ((Equiv.subLeft i).tsum_eq fun l => ‖q l‖).symm
    rw [hi, ← hq.tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun l => ?_) (hq.mul_right _))
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [negShift]
    split_ifs
    · exact ha.le_tsum _ fun _ _ => norm_nonneg _
    · simpa using tsum_nonneg fun _ => norm_nonneg _
  let W : ℤ → ℤ → 𝔸 := fun i p => if 0 ≤ p then conv (conv r dq') (negShift r i) p else 0
  have hW : ∀ i, Summable fun p => ‖W i p‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      simp only [W]
      split_ifs
      · exact le_rfl
      · simp) (summable_norm_conv ha' (summable_norm_negShift H.summable i))
  have h1 : ∀ i : ℤ, ∑ k ∈ range M,
      (∑ j ∈ range M, conv q (negShift r j) i * column q r dq dr k j) *
        column q r dq' dr' i k = -∑' p, conv q (negShift (conv r dq) p) i * W i p := by
    intro i
    have hk : ∀ k : ℤ, Summable fun p => conv q (negShift (conv r dq) p) i * posShift r k p :=
      fun k => Summable.of_norm_bounded ((summable_norm_posShift H.summable k).mul_left C)
        fun p => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _))
    simp_rw [H.sum_mul_column_eq, neg_mul, sum_neg_distrib, ← (hk _).tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun k _ => (hk _).mul_right _]
    refine congrArg _ (tsum_congr fun p => ?_)
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    by_cases hp : 0 ≤ p
    · simp only [W, posShift, if_pos hp]
      rw [← H'.conv_column_of_nonneg i hp, conv, tsum_eq_sum_range fun k hk => by
        rw [H'.column_eq_zero hk, mul_zero]]
    · simp only [W, posShift, if_neg hp, zero_mul, sum_const_zero]
  have h2 : ∀ p, ∑ i ∈ range M, τ (conv q (negShift (conv r dq) p) i * W i p) =
      ∑' m : ℤ, if 0 ≤ p ∧ m < 0 then τ (conv r dq' (p - m) * conv r dq (m - p)) else 0 := by
    intro p
    by_cases hp : 0 ≤ p
    · have hs := fun i =>
        (summable_norm_conv_term ha' (summable_norm_negShift H.summable i) p).of_norm
      have h3 : ∀ i : ℤ, τ (conv q (negShift (conv r dq) p) i * W i p) = ∑' m,
          τ (conv r dq' (p - m) * (negShift r i m * conv q (negShift (conv r dq) p) i)) := by
        intro i
        simp only [W, if_pos hp]
        rw [conv.eq_1 (conv r dq'), ← (hs i).tsum_mul_left, ((hs i).mul_left _).map_tsum _ hτ]
        exact tsum_congr fun m => by rw [hτ', mul_assoc]
      simp_rw [h3]
      rw [← Summable.tsum_finsetSum]
      · refine tsum_congr fun m => ?_
        rw [← map_sum, ← mul_sum, H.sum_negShift_mul hp]
        by_cases hm : m < 0
        · rw [negShift_of_neg hm, if_pos ⟨hp, hm⟩]
        · rw [negShift_of_nonneg (not_lt.1 hm), if_neg fun h => hm h.2, mul_zero, map_zero]
      · intro i _
        refine (((hs i).mul_right (conv q (negShift (conv r dq) p) i)).map τ hτ).congr fun m => ?_
        rw [Function.comp_apply, mul_assoc]
    · simp only [W, hp, if_false, mul_zero, map_zero, sum_const_zero, false_and, tsum_zero]
  have h4 : ∀ i : ℤ, Summable fun p => conv q (negShift (conv r dq) p) i * W i p := fun i =>
    Summable.of_norm_bounded ((hW i).mul_left C) fun p => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _))
  have h5 : ∀ i ∈ range M, ∑ k ∈ range M,
      τ ((∑ j ∈ range M, conv q (negShift r j) i * column q r dq dr k j) *
        column q r dq' dr' i k) =
      -∑' p, τ (conv q (negShift (conv r dq) p) i * W i p) := fun i _ => by
    rw [← map_sum, h1, map_neg, (h4 _).map_tsum _ hτ]
  have h6 : ∀ i ∈ range M,
      Summable fun p => τ (conv q (negShift (conv r dq) p) i * W i p) := fun i _ =>
    (h4 i).map τ hτ
  rw [sum_congr rfl h5, sum_neg_distrib, ← Summable.tsum_finsetSum h6]
  exact congrArg _ (tsum_congr h2)

end IsVariation

end FurtherTheory.Faithful.Wiener
