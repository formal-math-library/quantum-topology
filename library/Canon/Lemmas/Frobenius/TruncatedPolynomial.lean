/-
The truncated polynomial algebra `R[X]/(X³)` with a linear form and a copairing.
-/
import Canon.Lemmas.Frobenius.Handle
import Mathlib.RingTheory.AdjoinRoot

/-!
# The truncated polynomial algebra `R[X]/(X³)` with minus the coefficient of `X²`

On the algebra `R[X]/(X³)`, presented as `AdjoinRoot (X ^ 3)`, the linear form `ε` with
`ε (1) = ε (X) = 0` and `ε (X²) = -1` has the copairing `-(1 ⊗ X² + X ⊗ X + X² ⊗ 1)`: the pairs
`(1, -X²)`, `(X, -X)`, `(X², -1)` satisfy `∑ ε (a * x i) • y i = a = ∑ ε (y i * a) • x i`.  The
resulting coalgebra structure (`Frobenius.coalgebraOfCopairing`), which satisfies the Frobenius
laws, has the coproduct

`Δ (1) = -1 ⊗ X² - X ⊗ X - X² ⊗ 1`, `Δ (X) = -X ⊗ X² - X² ⊗ X`, `Δ (X²) = -X² ⊗ X²`,

and `μ (Δ 1) = -3 X²`.
-/

open scoped TensorProduct
open Polynomial

namespace Frobenius

section Truncated

variable (R : Type*) [CommRing R]

/-- The linear form on the truncated polynomial algebra `R[X]/(X³)` that reads off minus the
coefficient of `X²`. -/
noncomputable def truncatedForm : AdjoinRoot (X ^ 3 : R[X]) →ₗ[R] R :=
  (Submodule.liftQ _ (-Polynomial.lcoeff R 2)
      fun f (hf : f ∈ (Ideal.span {(X ^ 3 : R[X])}).restrictScalars R) => by
        have h := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.mp hf) 2 (by norm_num)
        simp [h]).comp
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {(X ^ 3 : R[X])})).symm.toLinearMap

/-- `truncatedForm` is minus the coefficient of `X²` of a representative. -/
theorem truncatedForm_mk (p : R[X]) :
    truncatedForm R (AdjoinRoot.mk (X ^ 3) p) = -p.coeff 2 :=
  rfl

/-- The family `1, X, X²` of `R[X]/(X³)`. -/
noncomputable def truncatedLeft : Fin 3 → AdjoinRoot (X ^ 3 : R[X]) :=
  ![1, AdjoinRoot.root _, AdjoinRoot.root _ ^ 2]

/-- The family `-X², -X, -1` of `R[X]/(X³)`. -/
noncomputable def truncatedRight : Fin 3 → AdjoinRoot (X ^ 3 : R[X]) :=
  ![-AdjoinRoot.root _ ^ 2, -AdjoinRoot.root _, -1]

/-- The class of a polynomial in `R[X]/(X³)` is that of its part of degree at most two. -/
theorem truncated_mk_eq (p : R[X]) :
    AdjoinRoot.mk (X ^ 3 : R[X]) p = p.coeff 0 • (1 : AdjoinRoot (X ^ 3 : R[X])) +
      p.coeff 1 • AdjoinRoot.root _ + p.coeff 2 • AdjoinRoot.root _ ^ 2 := by
  have h : AdjoinRoot.mk (X ^ 3 : R[X]) p =
      AdjoinRoot.mk (X ^ 3 : R[X]) (C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2) := by
    rw [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [coeff_X, coeff_C]
  rw [h]
  simp [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- The values of `truncatedForm` on the products of a class with `1`, `X` and `X²`. -/
theorem truncatedForm_mk_mul (p : R[X]) :
    truncatedForm R (AdjoinRoot.mk (X ^ 3) p * 1) = -p.coeff 2 ∧
      truncatedForm R (AdjoinRoot.mk (X ^ 3) p * AdjoinRoot.root _) = -p.coeff 1 ∧
      truncatedForm R (AdjoinRoot.mk (X ^ 3) p * AdjoinRoot.root _ ^ 2) = -p.coeff 0 := by
  refine ⟨by rw [mul_one, truncatedForm_mk], ?_, ?_⟩
  · rw [← AdjoinRoot.mk_X, ← map_mul, truncatedForm_mk, coeff_mul_X]
  · rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, truncatedForm_mk, coeff_mul_X_pow']
    simp

/-- First copairing identity for `R[X]/(X³)`, with pairs `(1, -X²)`, `(X, -X)`, `(X², -1)`. -/
theorem truncated_left (a : AdjoinRoot (X ^ 3 : R[X])) :
    ∑ i : Fin 3, truncatedForm R (a * truncatedLeft R i) • truncatedRight R i = a := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨h0, h1, h2⟩ := truncatedForm_mk_mul R p
    simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    rw [truncated_mk_eq]
    simp only [smul_neg, neg_smul, neg_neg]
    abel

/-- Second copairing identity for `R[X]/(X³)`. -/
theorem truncated_right (a : AdjoinRoot (X ^ 3 : R[X])) :
    ∑ i : Fin 3, truncatedForm R (truncatedRight R i * a) • truncatedLeft R i = a := by
  have h := truncated_left R a
  have e : ∀ z : AdjoinRoot (X ^ 3 : R[X]),
      truncatedForm R (-z * a) = -truncatedForm R (a * z) := fun z => by
    rw [neg_mul, map_neg, mul_comm]
  simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e] at h ⊢
  refine Eq.trans ?_ h
  simp only [smul_neg, neg_smul]
  abel

/-- The coalgebra structure on the truncated polynomial algebra `R[X]/(X³)` whose counit is
minus the coefficient of `X²` and whose coproduct sends `1` to `-1 ⊗ X² - X ⊗ X - X² ⊗ 1`. -/
@[reducible]
noncomputable def truncatedCoalgebra : Coalgebra R (AdjoinRoot (X ^ 3 : R[X])) :=
  coalgebraOfCopairing (truncatedForm R) Finset.univ (truncatedLeft R) (truncatedRight R)
    (truncated_left R) (truncated_right R)

/-- `X³ = 0` in `R[X]/(X³)`. -/
theorem truncated_root_pow_three : AdjoinRoot.root (X ^ 3 : R[X]) ^ 3 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- `Xⁿ = 0` in `R[X]/(X³)` for `n ≥ 3`. -/
theorem truncated_root_pow_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    AdjoinRoot.root (X ^ 3 : R[X]) ^ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, truncated_root_pow_three, zero_mul]

/-- `truncatedForm` vanishes at `1`. -/
theorem truncatedForm_one : truncatedForm R 1 = 0 := by
  rw [← map_one (AdjoinRoot.mk (X ^ 3 : R[X])), truncatedForm_mk]
  simp [coeff_one]

/-- `truncatedForm` vanishes at `X`. -/
theorem truncatedForm_root : truncatedForm R (AdjoinRoot.root _) = 0 := by
  rw [← AdjoinRoot.mk_X, truncatedForm_mk]
  simp [coeff_X]

/-- `truncatedForm` is `-1` at `X²`. -/
theorem truncatedForm_root_sq : truncatedForm R (AdjoinRoot.root _ ^ 2) = -1 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, truncatedForm_mk]
  simp

/-- The coproduct of `1` in `R[X]/(X³)` is `-1 ⊗ X² - X ⊗ X - X² ⊗ 1`. -/
theorem truncatedCoalgebra_comul_one :
    (truncatedCoalgebra R).comul 1 =
      -((1 : AdjoinRoot (X ^ 3 : R[X])) ⊗ₜ[R] (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2)) -
        AdjoinRoot.root (X ^ 3 : R[X]) ⊗ₜ[R] AdjoinRoot.root (X ^ 3 : R[X]) -
        (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2) ⊗ₜ[R] (1 : AdjoinRoot (X ^ 3 : R[X])) := by
  refine (copairingComul_apply _ _ _ _).trans ?_
  simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul,
    TensorProduct.tmul_neg]
  abel

/-- The coproduct of `X` in `R[X]/(X³)` is `-X ⊗ X² - X² ⊗ X`. -/
theorem truncatedCoalgebra_comul_root :
    (truncatedCoalgebra R).comul (AdjoinRoot.root (X ^ 3 : R[X])) =
      -(AdjoinRoot.root (X ^ 3 : R[X]) ⊗ₜ[R] (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2)) -
        (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2) ⊗ₜ[R] AdjoinRoot.root (X ^ 3 : R[X]) := by
  refine (copairingComul_apply _ _ _ _).trans ?_
  have h : AdjoinRoot.root (X ^ 3 : R[X]) * AdjoinRoot.root (X ^ 3 : R[X]) ^ 2 = 0 := by
    rw [← pow_succ', truncated_root_pow_three]
  simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, h,
    ← sq, TensorProduct.tmul_neg, TensorProduct.zero_tmul, neg_zero, add_zero]
  abel

/-- The coproduct of `X²` in `R[X]/(X³)` is `-X² ⊗ X²`. -/
theorem truncatedCoalgebra_comul_root_sq :
    (truncatedCoalgebra R).comul (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2) =
      -((AdjoinRoot.root (X ^ 3 : R[X]) ^ 2) ⊗ₜ[R] (AdjoinRoot.root (X ^ 3 : R[X]) ^ 2)) := by
  refine (copairingComul_apply _ _ _ _).trans ?_
  have h : AdjoinRoot.root (X ^ 3 : R[X]) ^ 2 * AdjoinRoot.root (X ^ 3 : R[X]) = 0 := by
    rw [← pow_succ, truncated_root_pow_three]
  have h' : AdjoinRoot.root (X ^ 3 : R[X]) ^ 2 * AdjoinRoot.root (X ^ 3 : R[X]) ^ 2 = 0 := by
    rw [sq (AdjoinRoot.root (X ^ 3 : R[X])), ← mul_assoc, ← sq, h, zero_mul]
  simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, h, h',
    TensorProduct.tmul_neg, TensorProduct.zero_tmul, neg_zero, add_zero]

/-- For `R[X]/(X³)` with minus the coefficient of `X²` as counit, `μ (Δ 1) = -3 X²`. -/
theorem mul'_comul_one_truncated :
    LinearMap.mul' R (AdjoinRoot (X ^ 3 : R[X])) ((truncatedCoalgebra R).comul 1) =
      -(3 • AdjoinRoot.root (X ^ 3 : R[X]) ^ 2) := by
  change LinearMap.mul' R (AdjoinRoot (X ^ 3 : R[X])) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  simp only [Fin.sum_univ_three, truncatedLeft, truncatedRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

end Truncated

end Frobenius
