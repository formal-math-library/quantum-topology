/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.ExteriorElement
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.MixedRows
import Canon.MatrixFactorization.Equivariant.FibreModule

/-!
# Pairs of matrices as generators

The group acts on pairs of matrices so that the pairing with the matrices `g₂⁻¹ X g₁` and
`g₁⁻¹ g₂` has the degree `t`. The products of the dual elementary matrices above and below the
diagonal have an invariant sum, up to products of upper triangular matrices.

## Main definitions

* `FurtherNotions.OblomkovRozansky.pairAction`, `FurtherNotions.OblomkovRozansky.pairForm`: the action and
  the pairing.

## Main results

* `FurtherNotions.OblomkovRozansky.sum_bilinear_sub_mem`: the invariance.
* `FurtherNotions.OblomkovRozansky.isLinearFamily_pairForm`: the pairing has the degree `t`.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- A pair of matrices. -/
abbrev MatrixPair (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ

/-- A matrix as a combination of elementary matrices. -/
theorem eq_sum_smul_single (P : Matrix (Fin n) (Fin n) ℂ) :
    P = ∑ x : Fin n × Fin n, P x.1 x.2 • single x.1 x.2 1 := by
  rw [Fintype.sum_prod_type]
  simp only [smul_single, smul_eq_mul, mul_one]
  exact matrix_eq_sum_single P

/-- A bilinear map on elementary matrices. -/
theorem bilinear_eq_sum {N : Type*} [AddCommGroup N] [Module ℂ N]
    (β : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] N)
    (P Q : Matrix (Fin n) (Fin n) ℂ) : β P Q = ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
      (P x.1 x.2 * Q y.1 y.2) • β (single x.1 x.2 1) (single y.1 y.2 1) := by
  conv_lhs => rw [eq_sum_smul_single P, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [eq_sum_smul_single Q, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

theorem mul_single_mul_apply (P Q : Matrix (Fin n) (Fin n) ℂ) (i j p q : Fin n) :
    (P * single i j (1 : ℂ) * Q : Matrix (Fin n) (Fin n) ℂ) p q = P p i * Q j q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The coefficients of the image under two upper triangular matrices of the sum of the products of
the dual elementary matrices above and below the diagonal. -/
def dualCoeff (b c : borelSubgroup n) (x y : Fin n × Fin n) : ℂ :=
  ∑ p : Fin n × Fin n with p.1 < p.2, borelMat n b x.1 p.1 * borelMat n c⁻¹ p.2 x.2 *
    (borelMat n c y.1 p.2 * borelMat n b⁻¹ p.1 y.2)

/-- Only the coefficients above the diagonal depend on the matrices. -/
theorem dualCoeff_eq {b c : borelSubgroup n} {x y : Fin n × Fin n}
    (h : ¬(x.1 < x.2 ∧ y.1 ≤ y.2)) : dualCoeff b c x y = dualCoeff 1 1 x y := by
  by_cases hx : x.1 < x.2
  · have hy : y.2 < y.1 := not_le.1 fun hy => h ⟨hx, hy⟩
    have key (b c : borelSubgroup n) : dualCoeff b c x y =
        (1 : Matrix (Fin n) (Fin n) ℂ) x.1 y.2 * (1 : Matrix (Fin n) (Fin n) ℂ) y.1 x.2 := by
      have hb : (1 : Matrix (Fin n) (Fin n) ℂ) = borelMat n b * borelMat n b⁻¹ := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have hc : (1 : Matrix (Fin n) (Fin n) ℂ) = borelMat n c * borelMat n c⁻¹ := by
        rw [← map_mul, mul_inv_cancel, map_one]
      conv_rhs => rw [hb, mul_apply, ← hb, hc, mul_apply, Finset.sum_mul_sum]
      rw [dualCoeff, Finset.sum_filter_of_ne, Fintype.sum_prod_type]
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · intro p _ hp
        have h1 := left_ne_zero_of_mul hp
        have h2 := right_ne_zero_of_mul hp
        have h3 : p.1 ≤ y.2 := not_lt.1 fun h => right_ne_zero_of_mul h2 (borelMat_of_lt _ h)
        have h4 : y.1 ≤ p.2 := not_lt.1 fun h => left_ne_zero_of_mul h2 (borelMat_of_lt _ h)
        exact h3.trans_lt (hy.trans_le h4)
    rw [key, key]
  · have key (b c : borelSubgroup n) : dualCoeff b c x y = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra h0
      have h1 := left_ne_zero_of_mul h0
      have h2 : x.1 ≤ p.1 := not_lt.1 fun h => left_ne_zero_of_mul h1 (borelMat_of_lt _ h)
      have h3 : p.2 ≤ x.2 := not_lt.1 fun h => right_ne_zero_of_mul h1 (borelMat_of_lt _ h)
      exact hx (h2.trans_lt ((Finset.mem_filter.1 hp).2.trans_le h3))
    rw [key, key]

theorem sum_bilinear_sub_mem {N : Type*} [AddCommGroup N] [Module ℂ N]
    (β : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] N) {U : Submodule ℂ N}
    (hU : ∀ p q s t, p < q → s ≤ t → β (single p q 1) (single s t 1) ∈ U) (b c : borelSubgroup n) :
    ∑ p : Fin n × Fin n with p.1 < p.2, β (borelMat n b * single p.1 p.2 1 * borelMat n c⁻¹)
        (borelMat n c * single p.2 p.1 1 * borelMat n b⁻¹) -
      ∑ p : Fin n × Fin n with p.1 < p.2, β (single p.1 p.2 1) (single p.2 p.1 1) ∈ U := by
  have h (b c : borelSubgroup n) : ∑ p : Fin n × Fin n with p.1 < p.2,
      β (borelMat n b * single p.1 p.2 1 * borelMat n c⁻¹)
        (borelMat n c * single p.2 p.1 1 * borelMat n b⁻¹) =
      ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
        dualCoeff b c x y • β (single x.1 x.2 1) (single y.1 y.2 1) := by
    simp only [dualCoeff, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun p _ => bilinear_eq_sum β _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
    rw [mul_single_mul_apply, mul_single_mul_apply]
  have h1 := h 1 1
  simp only [inv_one, map_one, one_mul, mul_one] at h1
  rw [h, h1, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [← sub_smul]
  by_cases hxy : x.1 < x.2 ∧ y.1 ≤ y.2
  · exact Submodule.smul_mem _ _ (hU _ _ _ _ hxy.1 hxy.2)
  · rw [dualCoeff_eq hxy, sub_self, zero_smul]
    exact zero_mem _

/-- The action on pairs of matrices under which the pairing with `g₂⁻¹ X g₁` and `u` has the
degree `t`. -/
def pairAction (n : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2)
    (MatrixPair n) where
  toFun h := (((h.2.2.2 * h.2.2.1 ^ 2 : ℂˣ) : ℂ) • LinearMap.mulLeftRight ℂ
      (borelMat n (h.2.1 0), borelMat n (h.2.1 1)⁻¹)).prodMap
    ((h.2.2.2 : ℂ) • LinearMap.mulLeftRight ℂ (borelMat n (h.2.1 1), borelMat n (h.2.1 0)⁻¹))
  map_one' := LinearMap.ext fun v => Prod.ext (by simp) (by simp)
  map_mul' g h := LinearMap.ext fun v => Prod.ext
    (by
      simp [smul_smul, Matrix.mul_assoc]
      congr 1
      ring) (by simp [smul_smul, Matrix.mul_assoc, mul_comm])

theorem pairAction_apply (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (v : MatrixPair n) : pairAction n h v =
      (((h.2.2.2 * h.2.2.1 ^ 2 : ℂˣ) : ℂ) • (borelMat n (h.2.1 0) * v.1 * borelMat n (h.2.1 1)⁻¹),
        (h.2.2.2 : ℂ) • (borelMat n (h.2.1 1) * v.2 * borelMat n (h.2.1 0)⁻¹)) :=
  rfl

/-- The pairing with `g₂⁻¹ X g₁` and `g₁⁻¹ g₂`. -/
def pairForm (z : (configurationSpace n 2).Point) :
    Module.Dual ℂ (MatrixPair n) :=
  (traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (mixedX z)).coprod
    (traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (transition z))

theorem pairForm_apply (z : (configurationSpace n 2).Point)
    (v : MatrixPair n) :
    pairForm z v = (v.1 * mixedX z).trace + (v.2 * transition z).trace :=
  rfl

/-- A matrix with regular entries is regular. -/
theorem matrix_mem_regularMaps {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)}
    {A : Z → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, (fun z => A z i j) ∈ R) :
    A ∈ regularMaps R (Matrix (Fin n) (Fin n) ℂ) :=
  regularMaps_pi fun i => regularMaps_pi fun j => regularMaps_complex.2 (h i j)

theorem mixedX_mem (i j : Fin n) :
    (fun z => mixedX z i j) ∈ (configurationSpace n 2).ring :=
  matrixMul_mem (matrixMul_mem (gInv_mem_configRing 1) X_mem_configRing) (g_mem_configRing 0) i j

theorem isLinearFamily_pairForm (n : ℕ) : IsLinearFamily (S := configurationSpace n 2)
    (pairAction n) pairForm where
  rational v := by
    let R := equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2
    have hb (k : Fin 2) (i j : Fin n) : (fun h => borelMat n (h.2.1 k) i j) ∈ R :=
      entry_mem_equivGroupRing k i j
    have hb' (k : Fin 2) (i j : Fin n) : (fun h => borelMat n (h.2.1 k)⁻¹ i j) ∈ R :=
      MatrixFactorization.inv_mem_equivGroupRing (fun _ => regularFunctions_inv_mem) (hb k i j)
    have hc (k k' : Fin 2) (P : Matrix (Fin n) (Fin n) ℂ) :
        (fun h : EquivGroup (GL (Fin n) ℂ) n 2 =>
          borelMat n (h.2.1 k) * P * borelMat n (h.2.1 k')⁻¹) ∈ regularMaps R _ :=
      matrix_mem_regularMaps (matrixMul_mem
        (matrixMul_mem (hb k) fun i j => Subalgebra.algebraMap_mem _ (P i j)) (hb' k'))
    have hμ : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.2 : ℂ)) ∈ R :=
      Algebra.subset_adjoin (Or.inr (by simp))
    have hl : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.1 : ℂ)) ∈ R :=
      Algebra.subset_adjoin (Or.inr (by simp))
    have hs : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 =>
        ((h.2.2.2 * h.2.2.1 ^ 2 : ℂˣ) : ℂ)) ∈ R := by
      simpa [Pi.mul_def, Pi.pow_def] using mul_mem hμ (pow_mem hl 2)
    refine (congrArg (· ∈ regularMaps R _) (funext fun h => ?_)).mp
      (add_mem (linearMap_comp_mem_regularMaps (LinearMap.inl ℂ _ _)
        (smul_mem_regularMaps hs (hc 0 1 v.1))) (linearMap_comp_mem_regularMaps
          (LinearMap.inr ℂ _ _) (smul_mem_regularMaps hμ (hc 1 0 v.2))))
    rw [pairAction_apply]
    simp
  regular v := by
    have h {A B : (configurationSpace n 2).Point → Matrix (Fin n) (Fin n) ℂ}
        (hA : ∀ i j, (fun z => A z i j) ∈ (configurationSpace n 2).ring)
        (hB : ∀ i j, (fun z => B z i j) ∈ (configurationSpace n 2).ring) :
        (fun z => (A z * B z).trace) ∈ (configurationSpace n 2).ring := by
      have := Subalgebra.sum_mem _ fun (i : Fin n) (_ : i ∈ Finset.univ) => matrixMul_mem hA hB i i
      convert this using 1
      funext z
      simp [Matrix.trace]
    exact add_mem (h (fun i j => Subalgebra.algebraMap_mem _ (v.1 i j)) mixedX_mem)
      (h (fun i j => Subalgebra.algebraMap_mem _ (v.2 i j)) fun i j => (transition_mem i j).1)
  weight h z v := by
    have hb (k : Fin 2) : borelMat n (h.2.1 k)⁻¹ * borelMat n (h.2.1 k) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have ht : transition (h • z) =
        borelMat n (h.2.1 0) * transition z * borelMat n (h.2.1 1)⁻¹ := by
      have hg : ∀ k, (h • z).g k = h.1 * z.g k * (h.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g h z
      simp only [transition, hg, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
        Units.inv_mul_cancel_left]
      rfl
    have key (A B P Q A' B' : Matrix (Fin n) (Fin n) ℂ) (hA : A' * A = 1) (hB : B' * B = 1) :
        (A * P * B' * (B * Q * A')).trace = (P * Q).trace := by
      rw [Matrix.mul_assoc (A * P), ← Matrix.mul_assoc B', ← Matrix.mul_assoc B', hB,
        Matrix.one_mul, Matrix.mul_assoc A, trace_mul_comm A, ← Matrix.mul_assoc P,
        Matrix.mul_assoc (P * Q), hA, Matrix.mul_one]
    rw [pairForm_apply, pairForm_apply, pairAction_apply, mixedX_smul, ht]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_smul,
      key _ _ _ _ _ _ (hb 0) (hb 1), key _ _ _ _ _ _ (hb 1) (hb 0), smul_eq_mul, ← Units.val_mul]
    rw [mul_comm h.2.2.2, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul, mul_add]

end FurtherNotions.OblomkovRozansky
