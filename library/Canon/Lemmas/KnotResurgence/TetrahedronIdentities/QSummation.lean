/-
Finite q-sums behind the identities of the tetrahedron index.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIndex

/-!
# Finite sums of inverse Pochhammer series

With `P n = 1 / (q; q)_n`, zero for negative `n`, and `q = t ^ 2`, three finite sums are evaluated:

* `∑ j, (-1) ^ j q ^ (j.choose 2) P j P (A - j) P (B - j) = q ^ (A B) P A P B`;
* the same identity with `q` replaced by `q⁻¹`;
* `∑ j, (-1) ^ j q ^ (j.choose 2) P j P (N - j)` is `1` for `N = 0` and `0` otherwise.

Each follows by induction on the first parameter from a split of the factor `1 - q ^ (A + 1)`.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex

/-- `1 / (q; q)_n` as a Laurent series, zero for negative `n`. -/
def intInvPochhammer (n : ℤ) : LaurentSeries ℤ :=
  if 0 ≤ n then (invPochhammer n.toNat : LaurentSeries ℤ) else 0

/-- The value at a natural number. -/
theorem intInvPochhammer_natCast (n : ℕ) :
    intInvPochhammer n = (invPochhammer n : LaurentSeries ℤ) := by
  simp [intInvPochhammer]

/-- The value at a negative number. -/
theorem intInvPochhammer_of_neg {n : ℤ} (h : n < 0) : intInvPochhammer n = 0 :=
  if_neg (not_le.2 h)

/-- The empty product. -/
theorem intInvPochhammer_zero : intInvPochhammer 0 = 1 := by
  simp [intInvPochhammer, invPochhammer_zero]

/-- The recursion, valid for every integer. -/
theorem intInvPochhammer_mul (n : ℤ) :
    intInvPochhammer n * (1 - varPow (2 * n)) = intInvPochhammer (n - 1) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [intInvPochhammer_of_neg h, intInvPochhammer_of_neg (show n - 1 < 0 by omega)]
  · rw [intInvPochhammer_of_neg (show (0 : ℤ) - 1 < 0 by omega)]; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    have hv : ((PowerSeries.X ^ (2 * (k + 1)) : PowerSeries ℤ) : LaurentSeries ℤ) =
        varPow (2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [HahnSeries.ofPowerSeries_X_pow]; push_cast; rfl
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, intInvPochhammer_natCast,
      intInvPochhammer_natCast, ← invPochhammer_succ_mul k, map_mul, map_sub, map_one, hv]

/-- The factor `1 - q ^ (n + 1)` can be cancelled. -/
theorem one_sub_varPow_ne_zero (n : ℕ) :
    (1 : LaurentSeries ℤ) - varPow (2 * ((n : ℤ) + 1)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : LaurentSeries ℤ => x.coeff 0) h
  simp only [coeff_sub, coeff_zero] at h0
  rw [coeff_single_of_ne (show (0 : ℤ) ≠ 2 * ((n : ℤ) + 1) by omega), sub_zero] at h0
  simp at h0

/-- The summand of the first identity. -/
def sumSummand (A B : ℤ) (j : ℕ) : LaurentSeries ℤ :=
  (-1) ^ j * varPow ((j : ℤ) * (j - 1)) * intInvPochhammer j * intInvPochhammer (A - j) *
    intInvPochhammer (B - j)

/-- `∑ (-1) ^ j q ^ (j.choose 2) / ((q)_j (q)_(A-j) (q)_(B-j)) = q ^ (A B) / ((q)_A (q)_B)`. -/
theorem sum_sumSummand (A : ℕ) (B : ℤ) :
    ∑ j ∈ range (A + 1), sumSummand A B j =
      varPow (2 * A * B) * intInvPochhammer A * intInvPochhammer B := by
  induction A generalizing B with
  | zero => simp [sumSummand, intInvPochhammer_zero]
  | succ A ih =>
    have split : ∀ j : ℕ, sumSummand (A + 1 : ℕ) B j * (1 - varPow (2 * ((A : ℤ) + 1))) =
        sumSummand A B j + (-1) ^ j * varPow ((j : ℤ) * (j - 1) + 2 * (A + 1 - j)) *
          intInvPochhammer ((j : ℤ) - 1) * intInvPochhammer ((A : ℤ) + 1 - j) *
          intInvPochhammer (B - j) := fun j => by
      rw [sumSummand, sumSummand, ← intInvPochhammer_mul (j : ℤ), varPow_add,
        show (A : ℤ) - j = (A + 1 - j) - 1 by ring, ← intInvPochhammer_mul ((A : ℤ) + 1 - j),
        show (2 * ((A : ℤ) + 1)) = 2 * j + 2 * (A + 1 - j) by ring, varPow_add]
      push_cast
      ring
    refine mul_right_cancel₀ (one_sub_varPow_ne_zero A) ?_
    rw [sum_mul, sum_congr rfl fun j _ => split j, sum_add_distrib,
      sum_range_succ _ (A + 1), sum_range_succ' _ (A + 1)]
    have hlast : sumSummand A B (A + 1) = 0 := by
      simp [sumSummand, intInvPochhammer_of_neg]
    have hsucc : ∀ i : ℕ, (-1) ^ (i + 1) *
        varPow (((i + 1 : ℕ) : ℤ) * ((i + 1 : ℕ) - 1) + 2 * (A + 1 - (i + 1 : ℕ))) *
          intInvPochhammer (((i + 1 : ℕ) : ℤ) - 1) *
          intInvPochhammer ((A : ℤ) + 1 - (i + 1 : ℕ)) * intInvPochhammer (B - (i + 1 : ℕ)) =
        -varPow (2 * A) * sumSummand A (B - 1) i := fun i => by
      rw [sumSummand]
      push_cast
      rw [show ((i : ℤ) + 1) * (i + 1 - 1) + 2 * (A + 1 - (i + 1)) =
          2 * A + i * (i - 1) by ring, varPow_add,
        show (i : ℤ) + 1 - 1 = i by ring, show (A : ℤ) + 1 - (i + 1) = A - i by ring,
        show B - ((i : ℤ) + 1) = B - 1 - i by ring]
      ring
    rw [sum_congr rfl fun i _ => hsucc i, ← mul_sum, ih, ih, hlast, Nat.cast_zero, zero_sub,
      intInvPochhammer_of_neg (show (-1 : ℤ) < 0 by omega)]
    have hA := intInvPochhammer_mul ((A : ℤ) + 1)
    rw [add_sub_cancel_right] at hA
    push_cast
    rw [← hA, ← intInvPochhammer_mul B,
      show 2 * ((A : ℤ) + 1) * B = 2 * A * B + 2 * B by ring, varPow_add (2 * (A : ℤ) * B)]
    have e : varPow (2 * (A : ℤ)) * varPow (2 * A * (B - 1)) =
        (varPow (2 * A * B) : LaurentSeries ℤ) := by
      rw [← varPow_add]; congr 1; ring
    linear_combination (-(intInvPochhammer ((A : ℤ) + 1)) *
      (1 - varPow (2 * ((A : ℤ) + 1))) * intInvPochhammer B * (1 - varPow (2 * B))) * e

/-- The summand of the identity at `q⁻¹`, without its constant sign. -/
def invSumSummand (A B : ℤ) (j : ℕ) : LaurentSeries ℤ :=
  varPow ((A - j) * (A - j - 1) + (B - j) * (B - j - 1) - 2 * j) * intInvPochhammer j *
    intInvPochhammer (A - j) * intInvPochhammer (B - j)

/-- The first identity at `q⁻¹`. -/
theorem sum_invSumSummand (A : ℕ) (B : ℤ) :
    ∑ j ∈ range (A + 1), invSumSummand A B j =
      varPow (A * (A - 1) + B * (B - 1) - 2 * A * B) * intInvPochhammer A *
        intInvPochhammer B := by
  induction A generalizing B with
  | zero => simp [invSumSummand, intInvPochhammer_zero]
  | succ A ih =>
    have split : ∀ j : ℕ, invSumSummand (A + 1 : ℕ) B j * (1 - varPow (2 * ((A : ℤ) + 1))) =
        varPow (2 * A) * invSumSummand A B j +
          varPow (((A : ℤ) + 1 - j) * (A - j) + (B - j) * (B - j - 1) - 2 * j) *
          intInvPochhammer ((j : ℤ) - 1) * intInvPochhammer ((A : ℤ) + 1 - j) *
          intInvPochhammer (B - j) := fun j => by
      rw [invSumSummand, invSumSummand, ← intInvPochhammer_mul (j : ℤ),
        show (A : ℤ) - j = (A + 1 - j) - 1 by ring, ← intInvPochhammer_mul ((A : ℤ) + 1 - j),
        show (2 * ((A : ℤ) + 1)) = 2 * j + 2 * (A + 1 - j) by ring, varPow_add (2 * (j : ℤ))]
      push_cast
      have e : varPow (2 * (A : ℤ)) * varPow (((A : ℤ) + 1 - j - 1) * (A + 1 - j - 1 - 1) +
            (B - j) * (B - j - 1) - 2 * j) =
          (varPow (((A : ℤ) + 1 - j) * (A + 1 - j - 1) + (B - j) * (B - j - 1) - 2 * j) *
            varPow (2 * (j : ℤ)) : LaurentSeries ℤ) := by
        rw [← varPow_add, ← varPow_add]; congr 1; ring
      linear_combination (-(intInvPochhammer (j : ℤ)) * intInvPochhammer ((A : ℤ) + 1 - j) *
        intInvPochhammer (B - j) * (1 - varPow (2 * ((A : ℤ) + 1 - j)))) * e
    refine mul_right_cancel₀ (one_sub_varPow_ne_zero A) ?_
    rw [sum_mul, sum_congr rfl fun j _ => split j, sum_add_distrib, ← mul_sum,
      sum_range_succ _ (A + 1), sum_range_succ' _ (A + 1)]
    have hlast : invSumSummand A B (A + 1) = 0 := by
      simp [invSumSummand, intInvPochhammer_of_neg]
    have hsucc : ∀ i : ℕ,
        varPow (((A : ℤ) + 1 - (i + 1 : ℕ)) * (A - (i + 1 : ℕ)) +
            (B - (i + 1 : ℕ)) * (B - (i + 1 : ℕ) - 1) - 2 * (i + 1 : ℕ)) *
          intInvPochhammer (((i + 1 : ℕ) : ℤ) - 1) *
          intInvPochhammer ((A : ℤ) + 1 - (i + 1 : ℕ)) * intInvPochhammer (B - (i + 1 : ℕ)) =
        varPow (-2) * invSumSummand A (B - 1) i := fun i => by
      rw [invSumSummand]
      push_cast
      rw [show ((A : ℤ) + 1 - (i + 1)) * (A - (i + 1)) +
            (B - (i + 1)) * (B - (i + 1) - 1) - 2 * (i + 1) =
          -2 + ((A - i) * (A - i - 1) + (B - 1 - i) * (B - 1 - i - 1) - 2 * i) by ring, varPow_add,
        show (i : ℤ) + 1 - 1 = i by ring, show (A : ℤ) + 1 - (i + 1) = A - i by ring,
        show B - ((i : ℤ) + 1) = B - 1 - i by ring]
      ring
    rw [sum_congr rfl fun i _ => hsucc i, ← mul_sum, ih, ih, hlast, Nat.cast_zero, zero_sub,
      intInvPochhammer_of_neg (show (-1 : ℤ) < 0 by omega)]
    have hA := intInvPochhammer_mul ((A : ℤ) + 1)
    rw [add_sub_cancel_right] at hA
    push_cast
    rw [← hA, ← intInvPochhammer_mul B]
    have e1 : varPow (2 * (A : ℤ)) * varPow (A * (A - 1) + B * (B - 1) - 2 * A * B) =
        (varPow (((A : ℤ) + 1) * (A + 1 - 1) + B * (B - 1) - 2 * (A + 1) * B) *
          varPow (2 * B) : LaurentSeries ℤ) := by
      rw [← varPow_add, ← varPow_add]; congr 1; ring
    have e2 : varPow (-2) * varPow (A * (A - 1) + (B - 1) * (B - 1 - 1) - 2 * A * (B - 1)) =
        (varPow (((A : ℤ) + 1) * (A + 1 - 1) + B * (B - 1) - 2 * (A + 1) * B) :
          LaurentSeries ℤ) := by
      rw [← varPow_add]; congr 1; ring
    linear_combination (intInvPochhammer ((A : ℤ) + 1) * (1 - varPow (2 * ((A : ℤ) + 1))) *
        intInvPochhammer B) * e1 +
      (intInvPochhammer ((A : ℤ) + 1) * (1 - varPow (2 * ((A : ℤ) + 1))) *
        intInvPochhammer B * (1 - varPow (2 * B))) * e2

/-- The summand of the alternating sum. -/
def altSummand (N : ℤ) (j : ℕ) : LaurentSeries ℤ :=
  (-1) ^ j * varPow ((j : ℤ) * (j - 1)) * intInvPochhammer j * intInvPochhammer (N - j)

/-- `∑ (-1) ^ j q ^ (j.choose 2) / ((q)_j (q)_(N-j))` is `1` at `N = 0` and else `0`. -/
theorem sum_altSummand (N : ℕ) :
    ∑ j ∈ range (N + 1), altSummand N j = if N = 0 then 1 else 0 := by
  induction N with
  | zero => simp [altSummand, intInvPochhammer_zero]
  | succ N ih =>
    rw [if_neg N.succ_ne_zero]
    have split : ∀ j : ℕ, altSummand (N + 1 : ℕ) j * (1 - varPow (2 * ((N : ℤ) + 1))) =
        altSummand N j + (-1) ^ j * varPow ((j : ℤ) * (j - 1) + 2 * (N + 1 - j)) *
          intInvPochhammer ((j : ℤ) - 1) * intInvPochhammer ((N : ℤ) + 1 - j) := fun j => by
      rw [altSummand, altSummand, ← intInvPochhammer_mul (j : ℤ), varPow_add,
        show (N : ℤ) - j = (N + 1 - j) - 1 by ring, ← intInvPochhammer_mul ((N : ℤ) + 1 - j),
        show (2 * ((N : ℤ) + 1)) = 2 * j + 2 * (N + 1 - j) by ring, varPow_add]
      push_cast
      ring
    refine mul_right_cancel₀ (one_sub_varPow_ne_zero N) ?_
    rw [sum_mul, sum_congr rfl fun j _ => split j, sum_add_distrib,
      sum_range_succ _ (N + 1), sum_range_succ' _ (N + 1)]
    have hlast : altSummand N (N + 1) = 0 := by simp [altSummand, intInvPochhammer_of_neg]
    have hsucc : ∀ i : ℕ, (-1) ^ (i + 1) *
        varPow (((i + 1 : ℕ) : ℤ) * ((i + 1 : ℕ) - 1) + 2 * (N + 1 - (i + 1 : ℕ))) *
          intInvPochhammer (((i + 1 : ℕ) : ℤ) - 1) *
          intInvPochhammer ((N : ℤ) + 1 - (i + 1 : ℕ)) =
        -varPow (2 * N) * altSummand N i := fun i => by
      rw [altSummand]
      push_cast
      rw [show ((i : ℤ) + 1) * (i + 1 - 1) + 2 * (N + 1 - (i + 1)) =
          2 * N + i * (i - 1) by ring, varPow_add,
        show (i : ℤ) + 1 - 1 = i by ring, show (N : ℤ) + 1 - (i + 1) = N - i by ring]
      ring
    rw [sum_congr rfl fun i _ => hsucc i, ← mul_sum, ih, hlast, Nat.cast_zero, zero_sub,
      intInvPochhammer_of_neg (show (-1 : ℤ) < 0 by omega)]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp [if_neg hN]

end ThreeDIndex

end
