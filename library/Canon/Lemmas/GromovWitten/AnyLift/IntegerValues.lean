/-
The coefficients of a rational function as combinations of its values at positive integers.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficients from values at positive integers

A function `f` of a positive integer `b` is a combination of `b, b², …, b^N` and of the fractions
`b / (1 + e b / m)` for `m ≤ d`.  Its coefficient at `b^(k+1)`, where the fractions are expanded, is
a combination of the values `f 1, …, f (N+d)`, with coefficients in any ring over the rational
numbers that contains `e`.  So bounds for the values, in a valuation for which `e` is small, are
bounds for the coefficients.

## Main results

* `GromovWitten.AnyLift.exists_coeff_functional`: the combination.
-/

open Finset Polynomial

namespace GromovWitten.AnyLift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The polynomial that is `1` at `b` and `0` at the other integers from `1` to `M`. -/
noncomputable def nodePolynomial (R : Type*) [CommRing R] [Algebra ℚ R] (M b : ℕ) : R[X] :=
  (Lagrange.basis (Icc 1 M) (fun n : ℕ => (n : ℚ)) b).map (algebraMap ℚ R)

/-- **Interpolation** under a linear map. -/
theorem sum_eval_mul_nodePolynomial (φ : R[X] →ₗ[R] R) {M : ℕ} {P : R[X]} (hP : P.natDegree < M) :
    ∑ b ∈ Icc 1 M, P.eval (b : R) * φ (nodePolynomial R M b) = φ P := by
  have hX : ∀ l < M, φ (X ^ l) = ∑ b ∈ Icc 1 M, (b : R) ^ l * φ (nodePolynomial R M b) := by
    intro l hl
    have h := Lagrange.eq_interpolate (s := Icc 1 M) (v := fun n : ℕ => (n : ℚ)) (f := X ^ l)
      (Nat.cast_injective.injOn) (by
        rw [degree_X_pow, Nat.card_Icc]
        exact_mod_cast hl)
    rw [Lagrange.interpolate_apply] at h
    have h' := congrArg (Polynomial.map (algebraMap ℚ R)) h
    rw [Polynomial.map_pow, map_X, Polynomial.map_sum] at h'
    rw [h', map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Polynomial.map_mul, map_C, C_mul', map_smul, smul_eq_mul, eval_pow, eval_X, map_pow,
      map_natCast]
    rfl
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' hP, map_sum]
  simp only [C_mul', map_smul, smul_eq_mul]
  rw [sum_congr rfl fun l hl => congrArg (P.coeff l * ·) (hX l (mem_range.1 hl))]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_eq_sum_range' hP, sum_mul]
  exact sum_congr rfl fun l _ => by ring

/-- **The coefficient at `b^(k+1)`** is a combination of the values at `1, …, N + d`. -/
theorem exists_coeff_functional {K : Type*} [Field K] (ι : R →+* K) (e : R) (N d k : ℕ) :
    ∃ c : ℕ → R,
      (∀ j < N, ∑ b ∈ Icc 1 (N + d), c b * (b : R) ^ (j + 1) = if j = k then 1 else 0) ∧
      ∀ m ∈ Icc 1 d, (∀ b ∈ Icc 1 (N + d), 1 + ι e * b / m ≠ 0) →
        ∑ b ∈ Icc 1 (N + d), ι (c b) * (b / (1 + ι e * b / m)) = (-ι e / m) ^ k := by
  have : CharZero K := charZero_of_injective_ringHom (ι.comp (algebraMap ℚ R)).injective
  set E : ℕ → R := fun m => (m : ℚ)⁻¹ • e
  have hq : ∀ (b : ℕ) (x : R), ι ((b : ℚ)⁻¹ • x) = ι x / b := fun b x => by
    rw [Algebra.smul_def, map_mul, div_eq_inv_mul]
    exact congrArg (· * ι x) ((eq_ratCast (ι.comp (algebraMap ℚ R)) _).trans (by push_cast; rfl))
  set L : ℕ → R[X] := fun m => 1 + C (E m) * X
  set D : R[X] := ∏ m ∈ Icc 1 d, L m
  have hinv : (D : PowerSeries R) * PowerSeries.invOfUnit (D : PowerSeries R) 1 = 1 := by
    refine PowerSeries.mul_invOfUnit _ _ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_prod]
    simp [L]
  set φ : R[X] →ₗ[R] R := PowerSeries.coeff k ∘ₗ
    LinearMap.mulRight R (PowerSeries.invOfUnit (D : PowerSeries R) 1) ∘ₗ
      (Polynomial.coeToPowerSeries.algHom R).toLinearMap
  have hφ : ∀ P : R[X], φ P =
      PowerSeries.coeff k ((P : PowerSeries R) * PowerSeries.invOfUnit (D : PowerSeries R) 1) :=
    fun P => by simp [φ]
  have hdeg : ∀ s : Finset ℕ, (∏ m ∈ s, L m).natDegree ≤ s.card := fun s => by
    refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans_eq
      (by rw [smul_eq_mul, mul_one]))
    simp only [L]
    compute_degree
  have hb0 : ∀ b ∈ Icc 1 (N + d), (b : ℚ) ≠ 0 := fun b hb =>
    Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hb).1; omega)
  refine ⟨fun b => (b : ℚ)⁻¹ • (D.eval (b : R) * φ (nodePolynomial R (N + d) b)), fun j hj => ?_,
    fun m hm hne => ?_⟩
  · have h := sum_eval_mul_nodePolynomial φ (M := N + d) (P := X ^ j * D)
      ((natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le j) (hdeg _))).trans_lt (by
        rw [Nat.card_Icc]
        omega))
    rw [hφ, Polynomial.coe_mul, mul_assoc, hinv, mul_one, Polynomial.coeff_coe, coeff_X_pow] at h
    rw [if_congr eq_comm rfl rfl, ← h]
    refine sum_congr rfl fun b hb => ?_
    have h1 : algebraMap ℚ R (b : ℚ)⁻¹ * (b : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (hb0 b hb), map_one]
    simp only [Algebra.smul_def, eval_mul, eval_pow, eval_X, pow_succ]
    linear_combination (D.eval (b : R) * φ (nodePolynomial R (N + d) b) * b ^ j) * h1
  · have hDm := mul_prod_erase (Icc 1 d) L hm
    have h := sum_eval_mul_nodePolynomial φ (M := N + d) (P := ∏ m ∈ (Icc 1 d).erase m, L m)
      ((hdeg _).trans_lt (by
        rw [card_erase_of_mem hm, Nat.card_Icc]
        have := mem_Icc.1 hm
        omega))
    set G := ((∏ m ∈ (Icc 1 d).erase m, L m : R[X]) : PowerSeries R) *
      PowerSeries.invOfUnit (D : PowerSeries R) 1
    have h1 : (L m : PowerSeries R) * G = 1 := by
      rw [← mul_assoc, ← Polynomial.coe_mul, hDm, hinv]
    have h2 : PowerSeries.mk (fun n => (-E m) ^ n) * (L m : PowerSeries R) = 1 := by
      ext n
      simp only [L, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, mul_add, mul_one, map_add, PowerSeries.coeff_mk, ← mul_assoc]
      obtain _ | n := n
      · simp
      · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ, mul_neg, neg_add_cancel]
    rw [hφ, show _ * _ = PowerSeries.mk fun n => (-E m) ^ n from
      (left_inv_eq_right_inv h2 h1).symm, PowerSeries.coeff_mk] at h
    rw [neg_div, ← hq, ← map_neg, ← map_pow, ← h, map_sum]
    refine sum_congr rfl fun b hb => ?_
    have hL : ι ((L m).eval (b : R)) = 1 + ι e * b / m := by
      simp only [L, eval_add, eval_one, eval_mul, eval_C, eval_X, map_add, map_one, map_mul, hq, E,
        map_natCast]
      ring
    have h3 : ι (D.eval (b : R)) =
        (1 + ι e * b / m) * ι ((∏ m ∈ (Icc 1 d).erase m, L m).eval (b : R)) := by
      rw [← hL, ← map_mul, ← eval_mul, hDm]
    have h4 : (b : K) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hb).1; omega)
    have h5 := hne b hb
    simp only [hq, map_mul, h3]
    field_simp

end GromovWitten.AnyLift
