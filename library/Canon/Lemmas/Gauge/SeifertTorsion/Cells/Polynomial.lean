/-
Integral polynomials in a rotation of finite order with a given axis.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Rotation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomials in a rotation

The chains on a boundary torus are integral polynomials in the rotation `P` of its loop.  On the
axis such a polynomial is its value at `1`, so one that is fixed by `P` is this value times the
projection to the axis.

* `Gauge.SeifertTorsion.IsAxis.vecMul_aeval`,
  `Gauge.SeifertTorsion.IsAxis.aeval_eq_smul_of_fixed`,
  `Gauge.SeifertTorsion.IsAxis.exists_aeval_eq_geom_sum`: the consequences.
-/

open Matrix Polynomial

namespace Gauge.SeifertTorsion

/-- A polynomial differs from its value at `1` by a multiple of `X - 1`. -/
theorem exists_sub_eval_one_eq {R : Type*} [Ring R] [Algebra ℤ R] (x : R) (g : ℤ[X]) :
    ∃ z : ℤ[X], aeval x g = ((g.eval 1 : ℤ) : R) + (x - 1) * aeval x z := by
  obtain ⟨z, hz⟩ : X - C 1 ∣ g - C (g.eval 1) := X_sub_C_dvd_sub_C_eval
  refine ⟨z, ?_⟩
  have h := congrArg (aeval x) hz
  simp only [map_sub, map_mul, aeval_X, aeval_C, map_one] at h
  rw [sub_eq_iff_eq_add'] at h
  simpa using h

namespace IsAxis

variable {P : Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → ℝ} {q : ℕ} (h : IsAxis P a q)
include h

/-- On the axis a polynomial in the rotation is its value at `1`. -/
theorem vecMul_aeval (g : ℤ[X]) : a ᵥ* aeval P g = ((g.eval 1 : ℤ) : ℝ) • a := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, vecMul_add, hf, hg, eval_add, Int.cast_add, add_smul]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def,
      vecMul_smul, h.vecMul_pow_axis]
    ext j
    simp

/-- A polynomial in the rotation that the rotation fixes is its value at `1` times the projection
to the axis. -/
theorem aeval_eq_smul_of_fixed {g : ℤ[X]} (hg : (P - 1) * aeval P g = 0) :
    aeval P g = ((g.eval 1 : ℤ) : ℝ) • vecMulVec a a := by
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hg
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨t, ht⟩ := h.exists_eq_smul (aeval P g *ᵥ v) (by rw [mulVec_mulVec, hg])
  have h2 : t = ((g.eval 1 : ℤ) : ℝ) * (a ⬝ᵥ v) := by
    have := congrArg (a ⬝ᵥ ·) ht
    simp only [dotProduct_mulVec, h.vecMul_aeval, dotProduct_smul, h.dotProduct_self,
      smul_dotProduct, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [ht, h2, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The inverse of a power is a power. -/
theorem pow_mul_pow_eq_one (k : ℕ) : P ^ k * P ^ (k * (q - 1)) = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne_zero
  rw [← pow_add, show k + k * (q - 1) = q * k by rw [hm, Nat.succ_sub_one, Nat.succ_mul]; ring,
    pow_mul, h.pow_eq_one, one_pow]

/-- Exponents which agree modulo `q` give the same power. -/
theorem pow_eq_pow_of_mod {k l : ℕ} (hkl : k % q = l % q) : P ^ k = P ^ l := by
  rw [pow_eq_pow_mod k h.pow_eq_one, pow_eq_pow_mod l h.pow_eq_one, hkl]

/-- **The ball of a solid torus.**  A polynomial `x` in the rotation with value `±1` on the axis
and `(P - 1) x = -p (P ^ c - 1) P ^ e` is `-(p C - d N) P ^ e` for a number `d` with
`(p c - d q) ^ 2 = 1`, where `C` and `N` are the sums of the powers below `c` and `q`. -/
theorem exists_aeval_eq_geom_sum {x : ℤ[X]} {p : ℤ} {c e : ℕ}
    (hx : (P - 1) * aeval P x = -((p : ℝ) • ((P ^ c - 1) * P ^ e)))
    (hx1 : x.eval 1 ^ 2 = 1) :
    ∃ d : ℝ, ((p : ℝ) * c - d * q) ^ 2 = 1 ∧
      aeval P x = -(((p : ℝ) • ∑ l ∈ Finset.range c, P ^ l -
        d • ∑ l ∈ Finset.range q, P ^ l) * P ^ e) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne_zero
  refine ⟨((p : ℝ) * c + (x.eval 1 : ℤ)) / q, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hq, sub_add_cancel_left, neg_sq]
    exact_mod_cast hx1
  set d := ((p : ℝ) * c + (x.eval 1 : ℤ)) / q with hd
  set D := aeval P x + ((p : ℝ) • ∑ l ∈ Finset.range c, P ^ l -
    d • ∑ l ∈ Finset.range q, P ^ l) * P ^ e with hD
  have hfix : P * D = D := by
    rw [← sub_eq_zero]
    have h1 : P * D - D = (P - 1) * D := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1, hD, Matrix.mul_add, hx, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, mul_geom_sum, mul_geom_sum, h.pow_eq_one, sub_self, smul_zero, sub_zero,
      Matrix.smul_mul, neg_add_cancel]
  have hax : a ᵥ* D = 0 := by
    rw [hD, vecMul_add, ← vecMul_vecMul, vecMul_sub, vecMul_smul, vecMul_smul, vecMul_sum,
      vecMul_sum, h.vecMul_aeval, Finset.sum_congr rfl fun l _ => h.vecMul_pow_axis l,
      Finset.sum_congr rfl fun l _ => h.vecMul_pow_axis l, Finset.sum_const, Finset.sum_const,
      Finset.card_range, Finset.card_range, sub_vecMul, smul_vecMul, smul_vecMul]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_vecMul, h.vecMul_pow_axis, smul_smul]
    rw [← sub_smul, ← add_smul, hd, div_mul_cancel₀ _ hq]
    simp
  refine eq_neg_of_add_eq_zero_left (Matrix.mulVec_injective (funext fun v => ?_))
  obtain ⟨t, ht⟩ := h.exists_eq_smul (D *ᵥ v) (by rw [mulVec_mulVec, hfix])
  have h2 : t = 0 := by
    have := congrArg (a ⬝ᵥ ·) ht
    simpa [dotProduct_mulVec, hax, h.dotProduct_self] using this.symm
  rw [← hD, ht, h2, zero_smul, zero_mulVec]

end IsAxis

end Gauge.SeifertTorsion
