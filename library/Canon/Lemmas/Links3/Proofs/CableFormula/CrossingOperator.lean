/-
The crossing of two strands of one colour as an automorphism of the tensor square.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Splitting
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TensorPower
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The crossing of a weight module as a Yang–Baxter operator

For a parameter that is not a root of unity the two crossings of two strands coloured by a weight
module are inverse matrices.  They give an automorphism of the tensor square, which solves the
Yang–Baxter equation when the module is one of quantum `sl₂`.

## Main definitions

* `Published3.Links.CrossingOperator.crossingEquiv`: the automorphism of a positive crossing.

## Main results

* `Published3.Links.CrossingOperator.crossingMatrix_true_mul_false`: the crossings are inverse.
* `Published3.Links.CrossingOperator.isYangBaxter_crossingEquiv`: the Yang–Baxter equation.
-/

open Matrix Finset TensorProduct
open scoped Kronecker

noncomputable section

namespace Published3.Links.CrossingOperator

open Canon.QHolonomicity Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ}

/-- The next coefficient of the R-matrix at the inverse parameter. -/
theorem braidingCoeff_inv_succ (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (k : ℕ) :
    (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1)) * braidingCoeff A⁻¹ (k + 1) =
      -((((A⁻¹ : Kˣ) : K) ^ 4) ^ k * ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 *
        braidingCoeff A⁻¹ k) := by
  have h := braidingCoeff_succ (forall_inv_pow_ne_one hA) k
  rw [inv_inv] at h
  have hm := congrArg ((((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1) * ·) h
  have e1 : (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1) * ((A : K) ^ 4) ^ (k + 1) = 1 := by
    rw [← mul_pow, ← mul_pow, Units.inv_mul, one_pow, one_pow]
  have e2 : (((A⁻¹ : Kˣ) : K) ^ 4) * (((A⁻¹ : Kˣ) : K) - (A : K) ^ 3) ^ 2 =
      ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 := by
    rw [Units.val_inv_eq_inv_val]
    field_simp [A.ne_zero]
    ring
  beta_reduce at hm
  linear_combination -hm - braidingCoeff A⁻¹ (k + 1) * e1 -
    (((A⁻¹ : Kˣ) : K) ^ 4) ^ k * braidingCoeff A⁻¹ k * e2

/-- The coefficients at the inverse parameter are those of the inverse series. -/
theorem sum_antidiagonal_braidingCoeff_inv (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) :
    ∀ n : ℕ, n ≠ 0 →
      ∑ p ∈ antidiagonal n, braidingCoeff A p.1 * braidingCoeff A⁻¹ p.2 = 0
  | 0, h => absurd rfl h
  | n + 1, _ => by
    set x := ((A⁻¹ : Kˣ) : K) ^ 4
    set C := ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2
    refine mul_left_cancel₀ (sub_ne_zero.2 (inv_pow_four_pow_ne_one hA n).symm) ?_
    change (1 - x ^ (n + 1)) * _ = (1 - x ^ (n + 1)) * 0
    rw [mul_zero, mul_sum]
    have key : ∀ p ∈ antidiagonal (n + 1),
        (1 - x ^ (n + 1)) * (braidingCoeff A p.1 * braidingCoeff A⁻¹ p.2) =
          x ^ p.2 * ((1 - x ^ p.1) * braidingCoeff A p.1) * braidingCoeff A⁻¹ p.2 +
            braidingCoeff A p.1 * ((1 - x ^ p.2) * braidingCoeff A⁻¹ p.2) := by
      intro p hp
      rw [← mem_antidiagonal.1 hp, pow_add]
      ring
    rw [sum_congr rfl key, sum_add_distrib, Nat.sum_antidiagonal_succ,
      Nat.sum_antidiagonal_succ']
    simp only [pow_zero, sub_self, zero_mul, mul_zero, zero_add, ← sum_add_distrib]
    refine sum_eq_zero fun p _ => ?_
    rw [braidingCoeff_succ hA, braidingCoeff_inv_succ hA]
    ring

open Polynomial in
/-- On a nilpotent element the two truncated series are inverse to each other. -/
theorem sum_pow_mul_sum_pow {R : Type*} [Ring R] [Algebra K R]
    (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {z : R} {B : ℕ} (hz : z ^ B = 0) :
    (∑ k ∈ range B, braidingCoeff A k • z ^ k) *
      (∑ k ∈ range B, braidingCoeff A⁻¹ k • z ^ k) = 1 := by
  let p : Kˣ → K[X] := fun a => ∑ k ∈ range B, monomial k (braidingCoeff a k)
  have hp : ∀ a, aeval z (p a) = ∑ k ∈ range B, braidingCoeff a k • z ^ k := fun a => by
    simp [p, aeval_monomial, Algebra.smul_def]
  have hc : ∀ a, ∀ k < B, (p a).coeff k = braidingCoeff a k := fun a k hk => by
    simp [p, coeff_monomial, hk]
  obtain ⟨r, hr⟩ : X ^ B ∣ p A * p A⁻¹ - 1 := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [coeff_sub, coeff_mul, coeff_one]
    have h1 : ∀ q ∈ antidiagonal n, (p A).coeff q.1 * (p A⁻¹).coeff q.2 =
        braidingCoeff A q.1 * braidingCoeff A⁻¹ q.2 := fun q hq => by
      have := mem_antidiagonal.1 hq
      rw [hc _ _ (by omega), hc _ _ (by omega)]
    rw [sum_congr rfl h1]
    split_ifs with h0
    · subst h0
      simp
    · rw [sum_antidiagonal_braidingCoeff_inv hA n h0, sub_zero]
  have h2 := congrArg (aeval z) hr
  rw [map_sub, map_mul, map_mul, map_pow, aeval_X, hz, zero_mul, map_one, hp, hp, sub_eq_zero]
    at h2
  exact h2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a positive crossing: the strands are exchanged, the weights act, and then the
powers of the raising operator on one strand and of the lowering operator on the other. -/
theorem crossingMatrix_true_eq (A : Kˣ) (M : WeightModule K ι) {B : ℕ} (hB : M.raise ^ B = 0) :
    crossingMatrix A true M = ((∑ k ∈ range B, braidingCoeff A k • (M.raise ⊗ₖ M.lower) ^ k) *
      diagonal fun y : ι × ι => ((A ^ (M.wt y.1 * M.wt y.2) : Kˣ) : K)).submatrix id
        Prod.swap := by
  ext x y
  rw [submatrix_apply, mul_diagonal, Matrix.sum_apply]
  simp only [crossingMatrix, braiding, if_true, Matrix.of_apply, id, Prod.fst_swap, Prod.snd_swap,
    WeightModule.kronecker_pow, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  rw [rMatrix]
  set k := ((M.wt x.1 - M.wt y.2) / 2).toNat with hk
  rw [sum_eq_single k, mul_assoc (braidingCoeff A k)]
  · intro j _ hj
    by_cases h : (M.raise ^ j) x.1 y.2 = 0
    · rw [h, zero_mul, mul_zero]
    · exact absurd (toNat_wt_sub h).symm hj
  · intro h
    rw [mem_range, not_lt] at h
    rw [← Nat.add_sub_cancel' h, pow_add, hB, zero_mul, Matrix.zero_apply, zero_mul, mul_zero]

/-- The matrix of a negative crossing: the same operators at the inverse parameter, in the other
order. -/
theorem crossingMatrix_false_eq (A : Kˣ) (M : WeightModule K ι) {B : ℕ} (hB : M.raise ^ B = 0) :
    crossingMatrix A false M = ((diagonal fun y : ι × ι =>
        ((A⁻¹ ^ (M.wt y.1 * M.wt y.2) : Kˣ) : K)) *
      ∑ k ∈ range B, braidingCoeff A⁻¹ k • (M.raise ⊗ₖ M.lower) ^ k).submatrix Prod.swap
        id := by
  have h := crossingMatrix_true_eq A⁻¹ M.dual (B := B) (by
    rw [WeightModule.dual, ← transpose_pow, hB, transpose_zero])
  rw [crossingMatrix_false, h, transpose_submatrix, transpose_mul, diagonal_transpose,
    transpose_sum]
  simp only [transpose_smul, transpose_pow, WeightModule.dual, ← kroneckerMap_transpose,
    transpose_transpose, neg_mul_neg]

/-- The two crossings of two strands are inverse to each other. -/
theorem crossingMatrix_true_mul_false (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) : crossingMatrix A true M * crossingMatrix A false M = 1 := by
  obtain ⟨B, hB⟩ := M.exists_raise_pow_eq_zero
  have hz : (M.raise ⊗ₖ M.lower) ^ B = 0 := by
    rw [WeightModule.kronecker_pow, hB, zero_kronecker]
  have hD : (diagonal fun y : ι × ι => ((A ^ (M.wt y.1 * M.wt y.2) : Kˣ) : K)) *
      (diagonal fun y : ι × ι => ((A⁻¹ ^ (M.wt y.1 * M.wt y.2) : Kˣ) : K)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext y
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  rw [crossingMatrix_true_eq A M hB, crossingMatrix_false_eq A M hB,
    ← submatrix_mul _ _ id Prod.swap id Prod.swap_bijective, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), hD, Matrix.one_mul, sum_pow_mul_sum_pow hA hz,
    submatrix_id_id]

/-- The positive crossing of two strands coloured by `M`, as an automorphism of the tensor square
of the space of `M`. -/
def crossingEquiv (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι) :
    (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι → K) ⊗[K] (ι → K) :=
  Matrix.toLinOfInv ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
    ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)) (crossingMatrix_true_mul_false hA M)
    (mul_eq_one_comm.1 (crossingMatrix_true_mul_false hA M))

/-- The matrix of the automorphism is that of a positive crossing. -/
theorem toMatrix_crossingEquiv (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι) :
    LinearMap.toMatrix ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
        ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)) (crossingEquiv hA M).toLinearMap =
      crossingMatrix A true M :=
  LinearMap.toMatrix_toLin _ _ _

/-- The matrix of the inverse automorphism is that of a negative crossing. -/
theorem toMatrix_crossingEquiv_symm (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) :
    LinearMap.toMatrix ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
        ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
        (crossingEquiv hA M).symm.toLinearMap =
      crossingMatrix A false M :=
  LinearMap.toMatrix_toLin _ _ _

section ThreeFactors

variable {W : Type*} [AddCommGroup W] [Module K W] (b : Module.Basis ι K W)
  (X : Module.End K (W ⊗[K] W))

/-- The matrix of an endomorphism of the tensor square acting on the last two of three
factors. -/
theorem toMatrix_lTensor :
    LinearMap.toMatrix (b.tensorProduct (b.tensorProduct b)) (b.tensorProduct (b.tensorProduct b))
        (X.lTensor W) =
      1 ⊗ₖ LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) X := by
  have h := TensorProduct.toMatrix_map b (b.tensorProduct b) b (b.tensorProduct b) LinearMap.id X
  rwa [LinearMap.toMatrix_id] at h

/-- The matrix of an endomorphism of the tensor square acting on the first two of three
factors. -/
theorem toMatrix_rTensor :
    LinearMap.toMatrix (b.tensorProduct (b.tensorProduct b)) (b.tensorProduct (b.tensorProduct b))
        ((TensorProduct.assoc K W W W).conj (X.rTensor W)) =
      leftPair (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) X) := by
  have key : ∀ (t : W ⊗[K] W) (k x y z : ι),
      (b.tensorProduct (b.tensorProduct b)).repr (TensorProduct.assoc K W W W (t ⊗ₜ b k))
          (x, y, z) = (b.tensorProduct b).repr t (x, y) * (1 : Matrix ι ι K) z k := by
    intro t k x y z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp [TensorProduct.add_tmul, hs, ht, add_mul]
    | tmul v w => simp [Finsupp.single_apply, one_apply, eq_comm, mul_comm]
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    LinearEquiv.conj_apply_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, key,
    leftPair, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_symm_apply, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]

end ThreeFactors

/-- The crossing of a module of quantum `sl₂` solves the Yang–Baxter equation. -/
theorem isYangBaxter_crossingEquiv (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) :
    TuraevBraid.IsYangBaxter (crossingEquiv hA M) := by
  have h := (crossingMatrix_yangBaxter hA hM).symm
  let e := (Pi.basisFun K ι).tensorProduct ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
  refine (LinearMap.toMatrix e e).injective ?_
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_lTensor, toMatrix_rTensor, toMatrix_crossingEquiv]
  exact h

/-- The operators of the braid words satisfy the braid relations. -/
theorem braidWordHom_crossingEquiv (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) (n : ℕ) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom (crossingEquiv hA M) n r = 1 :=
  TuraevBraid.yangBaxterArtin _ (isYangBaxter_crossingEquiv hA hM) n

end Published3.Links.CrossingOperator

end
