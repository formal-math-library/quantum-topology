/-
Powers of `Δ(w) (v ⊗ v)` when powers of `v` and `w` are unipotent of order two.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Polynomial powers of `Δ(w) (v ⊗ v)`

For a central `v` with `M = v ^ ℓ - 1` and `N = w ^ ℓ - 1` squaring to zero, the power
`(Δ(w) (v ⊗ v)) ^ (ℓ s)` is `(1 + s Δ N) ((1 + s M) ⊗ (1 + s M))`, so every linear form at it is a
polynomial in `s`. With `w = v⁻¹` this is the power `ℓ s` of the double braiding of a ribbon
element.

## Main results

* `HenningsSmall.exists_polynomial_comul_mul_pow`: the polynomiality.
-/

noncomputable section

open TensorProduct Polynomial

namespace HenningsSmall

/-- A natural power of `1 + x` with `x * x = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {S : Type*} [Semiring S] {x : S} (hx : x * x = 0)
    (s : ℕ) : (1 + x) ^ s = 1 + s • x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hx, smul_zero, add_zero,
      succ_nsmul, add_assoc]

variable {k A : Type*} [CommRing k] [Ring A] [Bialgebra k A] {v w : A} {ℓ : ℕ}

/-- A linear form at the powers of `Δ(w) (v ⊗ v)` in multiples of `ℓ` is a polynomial in the
multiple. -/
theorem exists_polynomial_comul_mul_pow (hv : ∀ x, v * x = x * v)
    (hM : (v ^ ℓ - 1) * (v ^ ℓ - 1) = 0) (hN : (w ^ ℓ - 1) * (w ^ ℓ - 1) = 0)
    (φ : A ⊗[k] A →ₗ[k] k) :
    ∃ Q : k[X], ∀ s : ℕ,
      φ ((Coalgebra.comul (R := k) w * (v ⊗ₜ[k] v)) ^ (ℓ * s)) = Q.eval (s : k) := by
  have hc : ∀ z : A ⊗[k] A, Commute z (v ⊗ₜ[k] v) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact Commute.zero_left _
    | tmul a b => simp [Commute, SemiconjBy, hv]
    | add x y hx hy => exact hx.add_left hy
  have hpow : ∀ {x : A}, (x ^ ℓ - 1) * (x ^ ℓ - 1) = 0 → ∀ s : ℕ,
      x ^ (ℓ * s) = 1 + s • (x ^ ℓ - 1) := fun {x} hx s => by
    rw [← one_add_pow_of_mul_self_eq_zero hx, add_sub_cancel, pow_mul]
  set D := Coalgebra.comul (R := k) (w ^ ℓ - 1)
  set M := v ^ ℓ - 1
  refine ⟨C (φ 1) + C (φ (M ⊗ₜ[k] 1 + (1 : A) ⊗ₜ[k] M + D)) * X +
    C (φ (M ⊗ₜ[k] M + D * (M ⊗ₜ[k] 1) + D * ((1 : A) ⊗ₜ[k] M))) * X ^ 2 +
    C (φ (D * (M ⊗ₜ[k] M))) * X ^ 3, fun s => ?_⟩
  rw [(hc _).mul_pow, Algebra.TensorProduct.tmul_pow, ← Bialgebra.comul_pow, hpow hM, hpow hN,
    map_add, Bialgebra.comul_one, map_nsmul]
  simp only [← Nat.cast_smul_eq_nsmul k, add_tmul, tmul_add, ← smul_tmul', tmul_smul, mul_add,
    add_mul, one_mul, mul_one, ← Algebra.TensorProduct.one_def, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

end HenningsSmall

end
