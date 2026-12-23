/-
The closed sum for the coloured invariants of the figure-eight knot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.QProperShifted
import Canon.Lemmas.Homfly.SymmetricColoured.Unknot
import Canon.Lemmas.QHolonomic.ProperBinomial

/-!
# The cyclotomic sum of the figure-eight knot

The sum `∑ s ≤ n, {a}_(n+s) {a v⁻¹}_s / ({s}! {n - s}!)`, where `{b}_m = ∏ t < m, {b v ^ t}`, is
the value of the unknot times `∑ s ≤ n, [n, s] ∏ j < s, {a v ^ (n+j)} {a v ^ (j-1)}`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.figureEightSeq`, with `Homfly.SymColour.figureEightSeq_eq_unknot_mul`;
* `Homfly.SymColour.figureEightTerm_add`: one base for four consecutive colours.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] (a v : Kˣ)

/-- The summand of index `s` for the colour `n`, zero for `n < s`. -/
def figureEightTerm (n : ℤ) (s : ℕ) : K :=
  shiftProd a v (n + s) * shiftProd (a * v ^ (-1 : ℤ)) v s * qFactInv v s * qFactInv v (n - s)

/-- The cyclotomic sum of the figure-eight knot. -/
def figureEightSeq (n : ℕ) : K :=
  ∑ s ∈ range (n + 1), figureEightTerm a v n s

/-- The product from `n` to `n + s`. -/
theorem shiftProd_natCast_add (n s : ℕ) :
    shiftProd a v ((n : ℤ) + s) =
      shiftProd a v n * ∏ j ∈ range s, shiftBrc a v ((n : ℤ) + j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, shiftProd_succ a v (by positivity), ih]
    ring

variable {a v}

/-- The summands above the colour vanish. -/
theorem figureEightTerm_of_lt {n : ℤ} {s : ℕ} (h : n < s) : figureEightTerm a v n s = 0 := by
  simp [figureEightTerm, qFactInv_of_neg v (sub_neg.2 h)]

/-- The sum as the value of the unknot times the reduced sum, with the Gaussian binomial written
in factorials. -/
theorem figureEightSeq_eq_unknot_mul (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (n : ℕ) :
    figureEightSeq a v n = unknotValue a v n * ∑ s ∈ range (n + 1),
      qFact v n / (qFact v s * qFact v ((n - s : ℕ) : ℤ)) *
        ∏ j ∈ range s, shiftBrc a v ((n : ℤ) + j) * shiftBrc a v ((j : ℤ) - 1) := by
  rw [figureEightSeq, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hf : ∀ m : ℕ, qFact v (m : ℤ) ≠ 0 := fun m => by
    rw [qFact_natCast_eq_prod]
    exact prod_ne_zero_iff.2 fun i _ => brc_natCast_succ_ne_zero h i
  have hp : ∏ t ∈ range n, brc v ((t : ℤ) + 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => brc_natCast_succ_ne_zero h i
  rw [figureEightTerm, ← Nat.cast_sub hs', shiftProd_natCast_add, shiftProd_natCast,
    shiftProd_natCast, qFactInv_of_nonneg v (Nat.cast_nonneg s),
    qFactInv_of_nonneg v (Nat.cast_nonneg _), unknotValue, prod_div_distrib, prod_mul_distrib,
    qFact_natCast_eq_prod v n,
    prod_congr rfl fun (j : ℕ) _ => (shiftBrc_mul_zpow a v (-1) (j : ℤ)).trans
      (by rw [neg_add_eq_sub])]
  have := hf s
  have := hf (n - s)
  field_simp

/-- One step of the inverse factorial, at every integer. -/
theorem qFactInv_eq_brc_mul (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (N : ℤ) :
    qFactInv v N = brc v (N + 1) * qFactInv v (N + 1) := by
  rcases lt_trichotomy N (-1) with hN | rfl | hN
  · rw [qFactInv_of_neg v (by omega), qFactInv_of_neg v (by omega), mul_zero]
  · rw [qFactInv_of_neg v (by omega), neg_add_cancel, brc_zero, zero_mul]
  · have hne : brc v (N + 1) ≠ 0 := by
      simpa using brc_ne_zero v hv one_ne_zero (n := N + 1) (by omega)
    rw [qFactInv_of_nonneg v (by omega : (0 : ℤ) ≤ N), qFactInv_of_nonneg v
      (by omega : (0 : ℤ) ≤ N + 1), qFact_succ v (by omega : (0 : ℤ) ≤ N), mul_inv,
      mul_inv_cancel_left₀ hne]

/-- The summands of four consecutive colours over one base. -/
theorem figureEightTerm_add (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n s : ℕ) {i : ℕ} (hi : i ≤ 3) :
    figureEightTerm a v ((n + i : ℕ) : ℤ) s =
      shiftProd a v ((n : ℤ) + s) * shiftProd (a * v ^ (-1 : ℤ)) v s * qFactInv v s *
          qFactInv v ((n : ℤ) + 3 - s) *
        ((∏ j ∈ range i, shiftBrc a v ((n : ℤ) + s + j)) *
          ∏ j ∈ Ico i 3, brc v ((n : ℤ) - s + 1 + j)) := by
  have hdown : ∀ m : ℕ, qFactInv v ((n : ℤ) + 3 - s - m) =
      (∏ j ∈ Ico (3 - m) 3, brc v ((n : ℤ) - s + 1 + j)) * qFactInv v ((n : ℤ) + 3 - s) ∨ 3 < m := by
    intro m
    induction m with
    | zero => exact Or.inl (by simp)
    | succ m ih =>
      rcases le_or_gt 3 m with hm | hm
      · exact Or.inr (by omega)
      refine Or.inl ?_
      rcases ih with ih | ih
      · rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 3 - (m + 1) < 3),
          show 3 - (m + 1) + 1 = 3 - m by omega, qFactInv_eq_brc_mul hv, mul_assoc,
          show (n : ℤ) + 3 - s - ((m + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 - s - m by push_cast; ring,
          ih, show (n : ℤ) - s + 1 + ((3 - (m + 1) : ℕ) : ℤ) = (n : ℤ) + 3 - s - m by omega]
      · omega
  rcases hdown (3 - i) with h | h
  · rw [show 3 - (3 - i) = i by omega,
      show (n : ℤ) + 3 - s - ((3 - i : ℕ) : ℤ) = ((n + i : ℕ) : ℤ) - s by omega] at h
    rw [figureEightTerm, h, Nat.cast_add, show (n : ℤ) + i + s = ((n + s : ℕ) : ℤ) + i by
      push_cast; ring, shiftProd_natCast_add]
    push_cast
    ring
  · omega

end Homfly.SymColour
