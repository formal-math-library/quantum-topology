/-
The Euler series of a braid with a symmetrizer is its skein trace.
-/
import Canon.Lemmas.FurtherTheory.KRSSEuler.BraidValue
import Canon.Lemmas.FurtherTheory.KRSSEuler.SkeinUnique
import Canon.Lemmas.FurtherTheory.KRSSEuler.SymTrace
import Canon.Lemmas.Homfly.ColumnColoured.EulerTrace

/-!
# The Euler series of a braid with a symmetrizer as a trace

Let `ι` carry Laurent series in `q` with coefficients Laurent polynomials in `a` injectively into
a field, `A` and `Q` being the images of `a` and `q`, and let `p = -Q⁻¹`.  Then the image of the
series of a braid on `N` strands, times `(A / p) ^ N` and the trace of the symmetriser of `r`
strands, is `(A / p) ^ r p ^ (r (r - 1))` times the trace at `v = A⁻¹`, `s = p` of the braid with
the symmetriser on its first `r` strands.

## Main results

* `FurtherTheory.KRSSEuler.mul_map_braidSeries`: this equality.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel KnotsQuivers Braid Homfly QuiverSeries.SkeinModel Homfly.ColumnColoured
open LaurentPolynomial (T)

variable {F : Type*} [Field F] {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} {A Q : Fˣ}

/-- The image of a power of `q`. -/
theorem map_single_one_zpow (hQ : (Q : F) = ι (HahnSeries.single 1 1)) (m : ℤ) :
    ι (HahnSeries.single m 1) = (Q : F) ^ m := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, HahnSeries.single_zero_one, map_one]
  | succ i ih =>
    rw [zpow_add_one₀ Q.ne_zero, ← ih, hQ, ← map_mul, HahnSeries.single_mul_single, mul_one]
  | pred i ih =>
    rw [zpow_sub_one₀ Q.ne_zero, ← ih, ← map_single_neg_one hQ, ← map_mul,
      HahnSeries.single_mul_single, mul_one, ← sub_eq_add_neg]

/-- The image of a power of `a`. -/
theorem map_C_T (hA : (A : F) = ι (HahnSeries.C (T 1))) (m : ℤ) :
    ι (HahnSeries.C (T m)) = (A : F) ^ m := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, LaurentPolynomial.T_zero, map_one, map_one]
  | succ i ih =>
    rw [zpow_add_one₀ A.ne_zero, ← ih, hA, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
  | pred i ih =>
    rw [zpow_sub_one₀ A.ne_zero, ← ih, ← map_C_T_neg_one hA, ← map_mul, ← map_mul,
      ← LaurentPolynomial.T_add, ← sub_eq_add_neg]

/-- The image of a monomial. -/
theorem map_single_zsmul_T (hA : (A : F) = ι (HahnSeries.C (T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) (p c i : ℤ) :
    ι (HahnSeries.single p (c • (T i : LaurentPolynomial ℤ))) =
      (c : F) * (A : F) ^ i * (Q : F) ^ p := by
  rw [show HahnSeries.single p (c • (T i : LaurentPolynomial ℤ)) =
      HahnSeries.C (c • T i) * HahnSeries.single p 1 by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one],
    map_mul, map_single_one_zpow hQ, zsmul_eq_mul, map_mul, map_mul, map_C_T hA,
    map_intCast, map_intCast]

/-- The powers of `Q²` differ from one. -/
theorem neg_inv_sq_pow_ne_one (hι : Function.Injective ι)
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) (n : ℕ) (hn : 0 < n) :
    (((-Q⁻¹ : Fˣ) : F) ^ 2) ^ n ≠ 1 := by
  rw [Units.val_neg, neg_sq, Units.val_inv_eq_inv_val, ← pow_mul, inv_pow, ne_eq, inv_eq_one,
    ← zpow_natCast, ← map_single_one_zpow hQ, ← map_one ι]
  intro h
  have h1 := congrArg (fun f : LaurentSeries (LaurentPolynomial ℤ) => f.coeff 0) (hι h)
  rw [HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_one, if_pos rfl] at h1
  exact one_ne_zero h1.symm

/-- The parameters `v = A⁻¹` and `s = -Q⁻¹` are general. -/
theorem parameters_ne (hι : Function.Injective ι) (hA : (A : F) = ι (HahnSeries.C (T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) :
    ((-Q⁻¹ : Fˣ) : F) - ((-Q⁻¹ : Fˣ) : F)⁻¹ ≠ 0 ∧ ((A⁻¹ : Fˣ) : F) ^ 2 ≠ 1 := by
  refine ⟨?_, fun h => sub_inv_a_ne_zero_of_injective hι hA ?_⟩
  · rw [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_sub_neg]
    exact sub_inv_ne_zero_of_injective hι hQ
  · have hA0 : (A : F) ≠ 0 := A.ne_zero
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at h
    field_simp
    linear_combination h

variable {K : (l : ℕ) → BimoduleComplex ℚ l} {r : ℕ}

/-- **The series as a trace.** -/
theorem mul_map_braidSeries (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r)
    (hι : Function.Injective ι) (hA : (A : F) = ι (HahnSeries.C (T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) {N : ℕ} (hN : r ≤ N) (y : BraidGroup N) :
    skeinTrace 1 A⁻¹ (-Q⁻¹) r (rowSym (-Q⁻¹) r) *
        ((A : F) / ((-Q⁻¹ : Fˣ) : F)) ^ N * ι (braidSeries K r y) =
      ((A : F) / ((-Q⁻¹ : Fˣ) : F)) ^ r * ((-Q⁻¹ : Fˣ) : F) ^ ((r : ℤ) * (r - 1)) *
        symTrace A⁻¹ (-Q⁻¹) r N y := by
  obtain ⟨hz, hv⟩ := parameters_ne hι hA hQ
  set U := skeinTrace 1 A⁻¹ (-Q⁻¹) r (rowSym (-Q⁻¹) r)
  set p : F := ((-Q⁻¹ : Fˣ) : F) with hp
  have hpQ : p = -(Q : F)⁻¹ := by rw [hp, Units.val_neg, Units.val_inv_eq_inv_val]
  have hp0 : p ≠ 0 := Units.ne_zero _
  have hA0 : (A : F) ≠ 0 := A.ne_zero
  refine sub_eq_zero.1 (eq_zero_of_skein_markov (c := (A : F)) (c' := (A : F)⁻¹)
    (z := p - p⁻¹) hz hr
    (fun N y => U * ((A : F) / p) ^ N * ι (braidSeries K r y) -
      ((A : F) / p) ^ r * p ^ ((r : ℤ) * (r - 1)) * symTrace A⁻¹ (-Q⁻¹) r N y)
    ?_ ?_ ?_ ?_ N hN y)
  · intro N hN x y i
    have hB := congrArg ι (braidSeries_skein hK hr hN x y i)
    rw [map_sub, map_mul, map_sub, map_single_neg_one hQ, ← hQ] at hB
    have hzz : p - p⁻¹ = (Q : F) - (Q : F)⁻¹ := by rw [hpQ, inv_neg, inv_inv]; ring
    have hS := symTrace_skein (v := A⁻¹) (s := -Q⁻¹) hN x y i
    rw [← hp] at hS
    linear_combination U * ((A : F) / p) ^ N * hB -
      ((A : F) / p) ^ r * p ^ ((r : ℤ) * (r - 1)) * hS -
      U * ((A : F) / p) ^ N * ι (braidSeries K r (x * y)) * hzz
  · intro m hm x y
    rw [braidSeries_markov_pos hr hm, symTrace_markov_pos hz hv hm, map_mul, HahnSeries.single_neg,
      map_neg, map_single_neg_one hQ, ← hpQ, pow_succ _ (m + 1), Units.val_inv_eq_inv_val, inv_inv]
    field_simp
  · intro m hm x y
    rw [braidSeries_markov_neg hr hm, symTrace_markov_neg hz hv hm, map_mul, HahnSeries.single_neg,
      map_neg, ← one_zsmul (T (-2)), map_single_zsmul_T hA hQ, pow_succ _ (m + 1),
      Units.val_inv_eq_inv_val, zpow_neg_one, Int.cast_one, one_mul, zpow_neg, zpow_ofNat,
      ← mul_neg, ← hpQ]
    field_simp
  · intro y
    obtain ⟨w, rfl⟩ := exists_mk_eq y
    rw [braidSeries_block hK hr, symTrace_block (neg_inv_sq_pow_ne_one hι hQ), map_mul,
      show (((wordExp w).negOnePow : ℤ) : LaurentPolynomial ℤ) =
        ((wordExp w).negOnePow : ℤ) • T 0 by rw [LaurentPolynomial.T_zero, zsmul_one],
      map_single_zsmul_T hA hQ, map_single_one_zpow hQ, Int.cast_negOnePow, zpow_zero, mul_one,
      sub_eq_zero]
    show U * _ * _ = _ * (p ^ wordExp w * U)
    generalize U = U'
    rw [hpQ]
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self (r : ℤ)
    rw [neg_eq_neg_one_mul ((Q : F))⁻¹, mul_zpow, mul_zpow, inv_zpow', inv_zpow',
      show ((-1 : F)) ^ ((r : ℤ) * (r - 1)) = 1 from Even.neg_one_zpow ⟨c, hc⟩]
    ring

end FurtherTheory.KRSSEuler
