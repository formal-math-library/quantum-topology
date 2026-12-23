/-
The recurrence of order three of the sum of the figure-eight knot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightSeq
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp

/-!
# The recurrence of the figure-eight knot

The summands of four consecutive colours are multiples of one base by Laurent polynomials of
degree three in `v ^ s`, so a telescoper with a constant certificate has order three.  Its
coefficients are polynomials in `x = v ^ (2 n)`, found at the nodes where all but one or two of
the multiples vanish.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.figureEightSeq_recurrence`: the recurrence.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The four coefficients of the recurrence of the figure-eight knot. -/
def figureEightCoeff (a q x : R) : ℕ → R
  | 0 => a ^ 2 * q ^ 5 * x ^ 2 * (a ^ 2 * x - 1) * (a ^ 2 * q ^ 8 * x ^ 2 - 1) *
      (a ^ 2 * q ^ 10 * x ^ 2 - 1)
  | 1 => -a * (a ^ 2 * q ^ 4 * x ^ 2 - 1) * (a ^ 2 * q ^ 10 * x ^ 2 - 1) *
      ((a ^ 2 * q ^ 2 * x ^ 2 - 1) * (a ^ 2 * q ^ 8 * x ^ 2 - 1) * (q ^ 4 * x - 1) -
        q ^ 4 * x * (a ^ 4 * q ^ 6 * x ^ 3 - 1) +
        a ^ 2 * q ^ 4 * x ^ 2 * (q ^ 4 * x - 1) * (q ^ 2 + 1))
  | 2 => q * (a ^ 2 * q ^ 2 * x ^ 2 - 1) * (a ^ 2 * q ^ 8 * x ^ 2 - 1) *
      ((a ^ 2 * q ^ 2 * x - 1) * ((a ^ 2 * q ^ 10 * x ^ 2 - 1) * (a ^ 2 * q ^ 4 * x ^ 2 - 1) +
          a ^ 2 * q ^ 6 * x ^ 2 * (q ^ 2 + 1)) -
        a ^ 2 * q ^ 2 * x * (a ^ 2 * q ^ 12 * x ^ 3 - 1))
  | 3 => -(a ^ 3) * q ^ 8 * x ^ 2 * (q ^ 6 * x - 1) * (a ^ 2 * q ^ 2 * x ^ 2 - 1) *
      (a ^ 2 * q ^ 4 * x ^ 2 - 1)
  | _ => 0

/-- The coefficients under a ring homomorphism. -/
theorem map_figureEightCoeff (φ : R →+* S) (a q x : R) (i : ℕ) :
    φ (figureEightCoeff a q x i) = figureEightCoeff (φ a) (φ q) (φ x) i := by
  rcases i with - | - | - | - | i <;> simp [figureEightCoeff]

end Coefficients

variable {K : Type*} [Field K]

/-- The identity of the certificate, in `X = v ^ n` and `S = v ^ s`. -/
theorem figureEight_telescoper {a q X S : K} (ha : a ≠ 0) (hq : q ≠ 0) (hX : X ≠ 0) (hS : S ≠ 0) :
    figureEightCoeff a q (X ^ 2) 0 *
          ((q * X / S - S / (q * X)) * (q ^ 2 * X / S - S / (q ^ 2 * X)) *
            (q ^ 3 * X / S - S / (q ^ 3 * X))) +
        figureEightCoeff a q (X ^ 2) 1 *
          ((a * X * S - 1 / (a * X * S)) * (q ^ 2 * X / S - S / (q ^ 2 * X)) *
            (q ^ 3 * X / S - S / (q ^ 3 * X))) +
        figureEightCoeff a q (X ^ 2) 2 *
          ((a * X * S - 1 / (a * X * S)) * (a * q * X * S - 1 / (a * q * X * S)) *
            (q ^ 3 * X / S - S / (q ^ 3 * X))) +
        figureEightCoeff a q (X ^ 2) 3 *
          ((a * X * S - 1 / (a * X * S)) * (a * q * X * S - 1 / (a * q * X * S)) *
            (a * q ^ 2 * X * S - 1 / (a * q ^ 2 * X * S))) =
      ((a ^ 2 * q ^ 2 * X ^ 4 - 1) * (a ^ 2 * q ^ 4 * X ^ 4 - 1) * (a ^ 2 * q ^ 6 * X ^ 4 - 1) *
          (a ^ 2 * q ^ 8 * X ^ 4 - 1) * (a ^ 2 * q ^ 10 * X ^ 4 - 1) / (q * X)) *
        ((a * X * S - 1 / (a * X * S)) * (a * S / q - q / (a * S)) *
            (q ^ 3 * X / S - S / (q ^ 3 * X)) - (S - 1 / S)) := by
  simp only [figureEightCoeff]
  field_simp
  ring

/-- The bracket of `a v ^ (n + s + j)`. -/
theorem bracket_add (a v : Kˣ) (n s j : ℕ) :
    shiftBrc a v ((n : ℤ) + s + j) = (a : K) * (v : K) ^ j * (v : K) ^ n * (v : K) ^ s -
      1 / ((a : K) * (v : K) ^ j * (v : K) ^ n * (v : K) ^ s) := by
  rw [shiftBrc_eq, zpow_neg, zpow_add₀ v.ne_zero, zpow_add₀ v.ne_zero, zpow_natCast, zpow_natCast,
    zpow_natCast, one_div, mul_inv, mul_inv, mul_inv]
  ring

/-- The bracket of `v ^ (n - s + j)`. -/
theorem bracket_sub (v : Kˣ) (n s j : ℕ) :
    brc v ((n : ℤ) - s + j) = (v : K) ^ j * (v : K) ^ n / (v : K) ^ s -
      (v : K) ^ s / ((v : K) ^ j * (v : K) ^ n) := by
  rw [brc, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg,
    zpow_add₀ v.ne_zero, zpow_sub₀ v.ne_zero, zpow_natCast, zpow_natCast, zpow_natCast,
    mul_inv, inv_div]
  ring

/-- **The recurrence of order three.** -/
theorem figureEightSeq_recurrence {a v : Kˣ} (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    ∑ i ∈ range 4, figureEightCoeff (a : K) v ((v : K) ^ (2 * n)) i *
      figureEightSeq a v (n + i) = 0 := by
  set X : K := (v : K) ^ n with hX
  let base : ℕ → K := fun s => shiftProd a v ((n : ℤ) + s) * shiftProd (a * v ^ (-1 : ℤ)) v s *
    qFactInv v s * qFactInv v ((n : ℤ) + 3 - s)
  let cert : ℕ → K := fun s =>
    (((a : K) ^ 2 * (v : K) ^ 2 * X ^ 4 - 1) * ((a : K) ^ 2 * (v : K) ^ 4 * X ^ 4 - 1) *
        ((a : K) ^ 2 * (v : K) ^ 6 * X ^ 4 - 1) * ((a : K) ^ 2 * (v : K) ^ 8 * X ^ 4 - 1) *
        ((a : K) ^ 2 * (v : K) ^ 10 * X ^ 4 - 1) / ((v : K) * X)) * (base s * brc v s)
  have hsum : ∀ i ∈ range 4, figureEightSeq a v (n + i) =
      ∑ s ∈ range (n + 4), figureEightTerm a v ((n + i : ℕ) : ℤ) s := fun i hi => by
    rw [figureEightSeq]
    refine sum_subset (range_mono (by have := mem_range.1 hi; omega)) fun s _ hs => ?_
    exact figureEightTerm_of_lt (by simp only [mem_range, not_lt] at hs; omega)
  have hstep : ∀ s, (∑ i ∈ range 4, figureEightCoeff (a : K) v ((v : K) ^ (2 * n)) i *
      figureEightTerm a v ((n + i : ℕ) : ℤ) s) = cert (s + 1) - cert s := by
    intro s
    have hb : base (s + 1) * brc v ((s + 1 : ℕ) : ℤ) = base s * (shiftBrc a v ((n : ℤ) + s) *
        shiftBrc (a * v ^ (-1 : ℤ)) v s * brc v ((n : ℤ) + 3 - s)) := by
      simp only [base, Nat.cast_succ]
      rw [show (n : ℤ) + (s + 1) = (n : ℤ) + s + 1 by ring, shiftProd_succ a v (by positivity),
        shiftProd_succ _ v (by positivity), qFactInv_eq_brc_mul hv (s : ℤ),
        qFactInv_eq_brc_mul hv ((n : ℤ) + 3 - (s + 1)),
        show (n : ℤ) + 3 - (s + 1) + 1 = (n : ℤ) + 3 - s by ring]
      ring
    have hterm : ∀ i ∈ range 4, figureEightTerm a v ((n + i : ℕ) : ℤ) s = base s *
        ((∏ j ∈ range i, shiftBrc a v ((n : ℤ) + s + j)) *
          ∏ j ∈ Ico i 3, brc v ((n : ℤ) - s + 1 + j)) := fun i hi =>
      figureEightTerm_add hv n s (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rw [sum_congr rfl fun i hi => by rw [hterm i hi]]
    have hmain := figureEight_telescoper (a := (a : K)) (q := (v : K)) (X := X)
      (S := (v : K) ^ s) a.ne_zero v.ne_zero (pow_ne_zero _ v.ne_zero) (pow_ne_zero _ v.ne_zero)
    have e : (v : K) ^ (2 * n) = X ^ 2 := by rw [hX, ← pow_mul, mul_comm]
    simp only [cert]
    rw [hb]
    simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero, e]
    rw [show Ico 0 3 = ({0, 1, 2} : Finset ℕ) from rfl,
      show Ico 1 3 = ({1, 2} : Finset ℕ) from rfl, show Ico 2 3 = ({2} : Finset ℕ) from rfl,
      show Ico 3 3 = (∅ : Finset ℕ) from rfl]
    simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, prod_empty, not_false_iff,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, zero_ne_one, or_self]
    have b0 := bracket_add a v n s 0
    have b1 := bracket_add a v n s 1
    have b2 := bracket_add a v n s 2
    have d1 := bracket_sub v n s 1
    have d2 := bracket_sub v n s 2
    have d3 := bracket_sub v n s 3
    have e3 : brc v ((n : ℤ) + 3 - s) = (v : K) ^ 3 * X / (v : K) ^ s -
        (v : K) ^ s / ((v : K) ^ 3 * X) := by
      rw [hX, ← d3]; congr 1; push_cast; ring
    have es : brc v (s : ℤ) = (v : K) ^ s - 1 / (v : K) ^ s := by
      simp [brc]
    have ea : shiftBrc (a * v ^ (-1 : ℤ)) v s = (a : K) * (v : K) ^ s / v -
        (v : K) / ((a : K) * (v : K) ^ s) := by
      simp [shiftBrc]
      ring
    push_cast at b0 b1 b2 d1 d2 d3
    rw [add_zero] at b0
    rw [show (n : ℤ) - s + 1 + ((0 : ℕ) : ℤ) = (n : ℤ) - s + 1 by simp,
      show (n : ℤ) - s + 1 + ((1 : ℕ) : ℤ) = (n : ℤ) - s + 2 by push_cast; ring,
      show (n : ℤ) - s + 1 + ((2 : ℕ) : ℤ) = (n : ℤ) - s + 3 by push_cast; ring,
      d1, d2, d3, e3, es, ea]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, b0, b1, b2, ← hX, pow_zero,
      pow_one, mul_one, one_mul]
    linear_combination base s * hmain
  rw [sum_congr rfl fun i hi => by rw [hsum i hi]]
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun s _ => hstep s, sum_range_sub cert]
  have h0 : cert 0 = 0 := by simp [cert, brc_zero]
  have h1 : cert (n + 4) = 0 := by
    simp only [cert, base]
    rw [qFactInv_of_neg v (by omega : (n : ℤ) + 3 - ((n + 4 : ℕ) : ℤ) < 0)]
    ring
  rw [h0, h1, sub_zero]

end Homfly.SymColour
