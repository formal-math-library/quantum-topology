/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.MatrixPairs
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# An odd form whose Koszul differential is the potential

The potential is the value of the pairing with `g₂⁻¹ X g₁` and `g₁⁻¹ g₂` on an invariant vector,
whose second matrix is `g₂⁻¹ X g₁ Y₁ - Y₂ g₂⁻¹ X g₁`. Subtracting the Koszul differential of a sum
over the elementary matrices above the diagonal gives a form that involves only strictly upper
triangular matrices.

## Main definitions

* `FurtherNotions.OblomkovRozansky.pairElement`: the form.

## Main results

* `FurtherNotions.OblomkovRozansky.koszulOp_pairElement`: its Koszul differential is the potential.
* `FurtherNotions.OblomkovRozansky.pairElement_mem_strictProducts`,
  `FurtherNotions.OblomkovRozansky.exists_pairElement_empty`: its coefficients.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherTheory.EquivariantSplitting
open ExteriorAlgebra (ι)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

variable (n) in
/-- The products of two strictly upper triangular matrices, of the first and the second copy. -/
def strictProducts : Submodule ℂ (ExteriorAlgebra ℂ (MatrixPair n)) :=
  (strictUpper n).map (ι ℂ ∘ₗ LinearMap.inl ℂ _ _) *
    (strictUpper n).map (ι ℂ ∘ₗ LinearMap.inr ℂ _ _)

/-- The product of `P` and `Q Y₁ - Y₂ Q`. -/
def pairProduct (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ExteriorAlgebra ℂ (MatrixPair n) :=
  (LinearMap.mul ℂ _).compl₁₂ (ι ℂ ∘ₗ LinearMap.inl ℂ _ _)
    (ι ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ (LinearMap.mulRight ℂ (z.Y 0) - LinearMap.mulLeft ℂ (z.Y 1)))

theorem pairProduct_apply (z : (configurationSpace n 2).Point) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    pairProduct z P Q = ι ℂ (P, 0) * ι ℂ (0, Q * z.Y 0 - z.Y 1 * Q) :=
  rfl

/-- The action on such a product. -/
theorem exteriorAction_pairProduct (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    exteriorAction (pairAction n) h (pairProduct z P Q) = pairProduct (h • z)
      (borelMat n (h.2.1 0) * P * borelMat n (h.2.1 1)⁻¹)
      (borelMat n (h.2.1 1) * Q * borelMat n (h.2.1 0)⁻¹) := by
  have hb (k : Fin 2) (A : Matrix (Fin n) (Fin n) ℂ) :
      borelMat n (h.2.1 k)⁻¹ * (borelMat n (h.2.1 k) * A) = A := by
    rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  have hY (k : Fin 2) : (h • z).Y k = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      (borelMat n (h.2.1 k) * z.Y k * borelMat n (h.2.1 k)⁻¹) := smul_Y h z k
  have h₁ : pairAction n h (P, 0) = ((h.2.2.2 * h.2.2.1 ^ 2 : ℂˣ) : ℂ) •
      (borelMat n (h.2.1 0) * P * borelMat n (h.2.1 1)⁻¹, 0) := by
    rw [pairAction_apply]
    simp
  have h₂ : borelMat n (h.2.1 1) * Q * borelMat n (h.2.1 0)⁻¹ * (h • z).Y 0 -
      (h • z).Y 1 * (borelMat n (h.2.1 1) * Q * borelMat n (h.2.1 0)⁻¹) =
      ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        (borelMat n (h.2.1 1) * (Q * z.Y 0 - z.Y 1 * Q) * borelMat n (h.2.1 0)⁻¹) := by
    rw [hY, hY, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    simp only [Matrix.mul_assoc, hb, Matrix.mul_sub, Matrix.sub_mul]
  have h₃ : pairAction n h (0, Q * z.Y 0 - z.Y 1 * Q) = (h.2.2.2 : ℂ) •
      (0, borelMat n (h.2.1 1) * (Q * z.Y 0 - z.Y 1 * Q) * borelMat n (h.2.1 0)⁻¹) := by
    rw [pairAction_apply]
    simp
  have h₄ (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
      ((0, c • A) : MatrixPair n) = c • (0, A) := by simp
  rw [pairProduct_apply, pairProduct_apply, h₂, h₄, exteriorAction_mul, exteriorAction_ι,
    exteriorAction_ι, h₁, h₃, map_smul, map_smul, map_smul, smul_mul_smul_comm, mul_smul_comm]
  congr 1
  push_cast
  ring

/-- Products of upper triangular matrices with the matrices `Y` are strictly upper triangular. -/
theorem mul_Y_sub_mem (z : (configurationSpace n 2).Point) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : ∀ i j, j < i → Q i j = 0) : Q * z.Y 0 - z.Y 1 * Q ∈ strictUpper n := by
  refine sub_mem ?_ ?_
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with h | h
    · rw [hQ i k h, zero_mul]
    · rw [z.Y_strict 0 k j (hij.trans h), mul_zero]
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge j k with h | h
    · rw [hQ k j h, mul_zero]
    · rw [z.Y_strict 1 i k (h.trans hij), zero_mul]

theorem single_mem_strictUpper {i j : Fin n} (h : i < j) : single i j (1 : ℂ) ∈ strictUpper n :=
  fun _ _ hkl => single_apply_of_ne _ _ _ _ _ fun ⟨hi, hj⟩ =>
    absurd h (not_lt.2 (hi ▸ hj ▸ hkl))

/-- The sum over the elementary matrices above the diagonal. -/
def dualElement (z : (configurationSpace n 2).Point) : ExteriorAlgebra ℂ (MatrixPair n) :=
  ∑ p : Fin n × Fin n with p.1 < p.2, pairProduct z (single p.1 p.2 1) (single p.2 p.1 1)

/-- The sum is invariant up to products of strictly upper triangular matrices. -/
theorem exteriorAction_dualElement_sub_mem (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) :
    exteriorAction (pairAction n) h (dualElement (h⁻¹ • z)) - dualElement z ∈ strictProducts n := by
  rw [dualElement, map_sum]
  simp only [exteriorAction_pairProduct, smul_inv_smul]
  refine sum_bilinear_sub_mem (pairProduct z) (fun p q s t hpq hst => ?_) (h.2.1 0) (h.2.1 1)
  exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem (single_mem_strictUpper hpq))
    (Submodule.mem_map_of_mem (mul_Y_sub_mem z fun i j hij => single_apply_of_ne _ _ _ _ _
      fun ⟨hi, hj⟩ => absurd hst (not_le.2 (hi ▸ hj ▸ hij))))

/-- The coefficients of the element are regular. -/
theorem dualElement_mem (n : ℕ) :
    dualElement (n := n) ∈ regularMaps (configurationSpace n 2).ring _ := by
  have h (P Q : Matrix (Fin n) (Fin n) ℂ) : (fun z => pairProduct z P Q) ∈
      regularMaps (configurationSpace n 2).ring _ := by
    have hQ : (fun z : (configurationSpace n 2).Point => Q * z.Y 0 - z.Y 1 * Q) ∈
        regularMaps (configurationSpace n 2).ring _ :=
      matrix_mem_regularMaps fun i j => sub_mem
        (matrixMul_mem (fun i j => Subalgebra.algebraMap_mem _ (Q i j)) (Y_mem_configRing 0) i j)
        (matrixMul_mem (Y_mem_configRing 1) (fun i j => Subalgebra.algebraMap_mem _ (Q i j)) i j)
    exact linearMap_comp_mem_regularMaps (LinearMap.mulLeft ℂ (ι ℂ ((P, 0) : MatrixPair n)) ∘ₗ
      ι ℂ ∘ₗ LinearMap.inr ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)) hQ
  refine (congrArg (· ∈ regularMaps _ _) (funext fun z => ?_)).mp
    (Submodule.sum_mem _ fun p (_ : p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) =>
      h (single p.1 p.2 1) (single p.2 p.1 1))
  exact Finset.sum_apply _ _ _

/-- The derivatives of the sum are products of strictly upper triangular matrices. -/
theorem lie_dualElement_mem (a : Root n 2) (z : (configurationSpace n 2).Point) :
    (configurationSpace n 2).lie (exteriorAction (pairAction n)) a dualElement z ∈
      strictProducts n := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  have hρ := exteriorAction_rational (isLinearFamily_pairForm n).rational
  refine (curveDeriv_linearMap ((strictProducts n).mkQ ∘ₗ LinearMap.proj z)
    (curve_mem hρ a (dualElement_mem n))).symm.trans ?_
  rw [show (fun t => ((strictProducts n).mkQ ∘ₗ LinearMap.proj z)
      ((configurationSpace n 2).mapRep (exteriorAction (pairAction n)) (rootSubgroup a t)
        dualElement)) = fun _ => (strictProducts n).mkQ (dualElement z) from
    funext fun t => (Submodule.Quotient.eq _).2 (exteriorAction_dualElement_sub_mem _ z),
    curveDeriv_const]

/-- The vector whose pairing is the potential. -/
def potentialVector (z : (configurationSpace n 2).Point) : MatrixPair n :=
  (0, mixedX z * z.Y 0 - z.Y 1 * mixedX z)

theorem pairForm_potentialVector (z : (configurationSpace n 2).Point) :
    pairForm z (potentialVector z) = potential n z := by
  rw [pairForm_apply, potential_eq_trace_mixedX, potentialVector]
  simp

/-- The vector is invariant, up to the degree `t`. -/
theorem potentialVector_smul (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) :
    potentialVector (h • z) = (h.2.2.2 : ℂ) • pairAction n h (potentialVector z) := by
  have hb (k : Fin 2) (A : Matrix (Fin n) (Fin n) ℂ) :
      borelMat n (h.2.1 k)⁻¹ * (borelMat n (h.2.1 k) * A) = A := by
    rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  have hY (k : Fin 2) : (h • z).Y k = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      (borelMat n (h.2.1 k) * z.Y k * borelMat n (h.2.1 k)⁻¹) := smul_Y h z k
  have hs : ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) =
      (h.2.2.2 : ℂ) * h.2.2.2 := by
    rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul,
      sq]
  rw [potentialVector, potentialVector, pairAction_apply, mixedX_smul, hY, hY]
  refine Prod.ext (by simp) ?_
  simp only [Prod.smul_mk]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ), hs,
    ← smul_sub, smul_smul]
  congr 1
  simp only [Matrix.mul_assoc, hb, Matrix.mul_sub, Matrix.sub_mul]

theorem potentialVector_mem (n : ℕ) :
    (fun z => ι ℂ (potentialVector z)) ∈ regularMaps (configurationSpace n 2).ring _ := by
  have h : (fun z => mixedX z * z.Y 0 - z.Y 1 * mixedX z) ∈
      regularMaps (configurationSpace n 2).ring _ :=
    matrix_mem_regularMaps fun i j => sub_mem (matrixMul_mem mixedX_mem (Y_mem_configRing 0) i j)
      (matrixMul_mem (Y_mem_configRing 1) mixedX_mem i j)
  exact linearMap_comp_mem_regularMaps (ι ℂ ∘ₗ
    LinearMap.inr ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)) h

/-- The derivatives of the vector vanish. -/
theorem lie_potentialVector (a : Root n 2) :
    (configurationSpace n 2).lie (exteriorAction (pairAction n)) a
      (fun z => ι ℂ (potentialVector z)) = 0 := by
  have h : (fun t => (configurationSpace n 2).mapRep (exteriorAction (pairAction n))
      (rootSubgroup a t) fun z => ι ℂ (potentialVector z)) = fun _ z => ι ℂ (potentialVector z) :=
    funext fun t => funext fun z => by
      have e := potentialVector_smul (rootSubgroup (G := GL (Fin n) ℂ) a t)
        ((rootSubgroup (G := GL (Fin n) ℂ) a t)⁻¹ • z)
      rw [smul_inv_smul, show ((rootSubgroup (G := GL (Fin n) ℂ) a t).2.2.2 : ℂ) = 1 from rfl,
        one_smul] at e
      rw [mapRep_apply, exteriorAction_ι, ← e]
  rw [lie, h, curveDeriv_const]

/-- The odd form, with values in the exterior algebra of the pairs of matrices. -/
def pairElement (n : ℕ) : Finset (Root n 2) → (configurationSpace n 2).Point →
    ExteriorAlgebra ℂ (MatrixPair n) :=
  (Forms.single ∅ fun z => ι ℂ (potentialVector z)) -
    koszulOp (pairAction n) pairForm (Forms.single ∅ dualElement)

theorem pairElement_mem (n : ℕ) : pairElement n ∈ (configurationSpace n 2).cochains _ :=
  sub_mem (single_mem_cochains ∅ (potentialVector_mem n))
    ((isLinearFamily_pairForm n).koszulOp_mem (single_mem_cochains ∅ (dualElement_mem n)))

/-- The Koszul differential of the form is the potential. -/
theorem koszulOp_pairElement (n : ℕ) : koszulOp (pairAction n) pairForm (pairElement n) =
    Forms.single ∅ fun z => algebraMap ℂ _ (potential n z) := by
  have h := isLinearFamily_pairForm n
  have hψ := single_mem_cochains ∅ (dualElement_mem n)
  have e := h.koszulOp_add (pairElement_mem n) (h.koszulOp_mem hψ)
  rw [h.koszulOp_koszulOp hψ, add_zero, pairElement, sub_add_cancel] at e
  rw [pairElement, ← e]
  funext T z
  by_cases hT : T = ∅
  · subst hT
    rw [koszulOp_single_apply_empty, Forms.single_apply_self]
    exact (CliffordAlgebra.contractLeft_ι _ _ _).trans
      (congrArg _ (pairForm_potentialVector z))
  · rw [koszulOp_single_apply_of_ne _ hT, Forms.single_apply_ne hT]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [lie_potentialVector]
    simp

/-- The form is odd. -/
theorem totalSign_pairElement (n : ℕ) :
    Forms.totalSign (exteriorSign _) (pairElement n) = -pairElement n := by
  have h₁ : Forms.totalSign (exteriorSign (MatrixPair n)) (Forms.single (∅ : Finset (Root n 2))
      fun z => ι ℂ (potentialVector z)) = -Forms.single ∅ fun z => ι ℂ (potentialVector z) := by
    rw [Forms.totalSign_single]
    funext T z
    by_cases hT : T = ∅
    · subst hT
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne hT]
  have h₂ : Forms.totalSign (exteriorSign (MatrixPair n))
      (Forms.single (∅ : Finset (Root n 2)) dualElement) = Forms.single ∅ dualElement := by
    rw [Forms.totalSign_single]
    funext T z
    by_cases hT : T = ∅
    · subst hT
      simp [Forms.single_apply_self, dualElement, pairProduct_apply]
    · simp [Forms.single_apply_ne hT]
  have h₃ := (isLinearFamily_pairForm n).totalSign_koszulOp
    (single_mem_cochains ∅ (dualElement_mem n))
  rw [h₂] at h₃
  have h₄ : pairElement n + koszulOp (pairAction n) pairForm (Forms.single ∅ dualElement) =
      Forms.single ∅ fun z => ι ℂ (potentialVector z) := sub_add_cancel _ _
  rw [← h₄, Forms.totalSign_add, h₃, neg_add] at h₁
  exact add_right_cancel h₁

/-- The form has the degree `t`. -/
theorem pairElement_smul (s : StrongGroup (GL (Fin n) ℂ) n 2) (T : Finset (Root n 2))
    (z : (configurationSpace n 2).Point) : pairElement n T (strongIncl _ n 2 s • z) =
      ((monomialWeight _ T s : ℂ) * s.2.2.2) •
        exteriorAction (pairAction n) (strongIncl _ n 2 s) (pairElement n T z) := by
  have h₁ : Forms.single ∅ (fun z => ι ℂ (potentialVector z)) T (strongIncl _ n 2 s • z) =
      ((monomialWeight _ T s : ℂ) * s.2.2.2) • exteriorAction (pairAction n) (strongIncl _ n 2 s)
        (Forms.single ∅ (fun z => ι ℂ (potentialVector z)) T z) := by
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, potentialVector_smul, exteriorAction_ι, map_smul]
      simp [monomialWeight, strongIncl]
    · simp [Forms.single_apply_ne hT]
  have h₂ := (isLinearFamily_pairForm n).koszulOp_weight (p := 0)
    (single_mem_cochains ∅ (dualElement_mem n)) (fun s T z => ?_) s T z
  · rw [zero_add, pow_one] at h₂
    have e (z : (configurationSpace n 2).Point) : pairElement n T z = Forms.single ∅
      (fun z => ι ℂ (potentialVector z)) T z -
        koszulOp (pairAction n) pairForm (Forms.single ∅ dualElement) T z := rfl
    rw [e, e, h₁, h₂, map_sub, smul_sub]
  · by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, dualElement, dualElement, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hd (c d : Fin n → ℂˣ) (i j : Fin n) : borelMat n (borelDiag c) * single i j (1 : ℂ) *
          borelMat n (borelDiag d)⁻¹ = ((c i * (d j)⁻¹ : ℂˣ) : ℂ) • single i j 1 := by
        rw [← map_inv, borelMat_borelDiag, borelMat_borelDiag]
        ext k l
        simp only [mul_diagonal, diagonal_mul, single_apply, Matrix.smul_apply]
        split_ifs with h
        · simp [h.1, h.2]
        · simp
      rw [exteriorAction_pairProduct, show (strongIncl (GL (Fin n) ℂ) n 2 s).2.1 =
        fun k => borelDiag (s.2.1 k) from rfl, hd, hd, map_smul, map_smul, LinearMap.smul_apply,
        smul_smul, smul_smul]
      have hs : ((s.2.1 1 p.2 * (s.2.1 0 p.1)⁻¹ : ℂˣ) : ℂ) *
          ((s.2.1 0 p.1 * (s.2.1 1 p.2)⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, Units.val_one]
      rw [mul_assoc, hs]
      simp [monomialWeight]
    · simp [Forms.single_apply_ne hT]

/-- The coefficients with forms are products of strictly upper triangular matrices. -/
theorem pairElement_mem_strictProducts {T : Finset (Root n 2)} (hT : T ≠ ∅)
    (z : (configurationSpace n 2).Point) : pairElement n T z ∈ strictProducts n := by
  rw [pairElement, Pi.sub_apply, Pi.sub_apply, Forms.single_apply_ne hT, Pi.zero_apply, zero_sub,
    koszulOp_single_apply_of_ne _ hT]
  refine neg_mem (Submodule.sum_mem _ fun a _ => ?_)
  split_ifs
  · exact lie_dualElement_mem a z
  · exact zero_mem _

/-- The coefficient without forms is a pair of strictly upper triangular matrices. -/
theorem exists_pairElement_empty (z : (configurationSpace n 2).Point) :
    ∃ P ∈ strictUpper n, ∃ Q ∈ strictUpper n, pairElement n ∅ z = ι ℂ (P, Q) ∧
      (z.X = 0 → Q = 0) := by
  let d := pairForm z
  let N := mixedX z - ∑ p : Fin n × Fin n with p.1 < p.2, mixedX z p.2 p.1 • single p.2 p.1 1
  have hN (i j : Fin n) (hij : j < i) : N i j = 0 := by
    show mixedX z i j - (∑ p : Fin n × Fin n with p.1 < p.2,
      mixedX z p.2 p.1 • single p.2 p.1 (1 : ℂ)) i j = 0
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (j, i) (by simpa) fun p _ hp => ?_]
    · simp
    · rw [Matrix.smul_apply, single_apply_of_ne _ _ _ _ _ fun h => hp (Prod.ext h.2 h.1), smul_zero]
  let P := ∑ p : Fin n × Fin n with p.1 < p.2,
    (d (0, single p.2 p.1 1 * z.Y 0 - z.Y 1 * single p.2 p.1 1)) • single p.1 p.2 (1 : ℂ)
  refine ⟨P, Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
    (single_mem_strictUpper (Finset.mem_filter.1 hp).2), N * z.Y 0 - z.Y 1 * N,
    mul_Y_sub_mem z hN, ?_, fun hX => ?_⟩
  · have hc (v w : MatrixPair n) : CliffordAlgebra.contractLeft d (ι ℂ v * ι ℂ w) =
        ι ℂ (d v • w - d w • v) := by
      have h₁ : CliffordAlgebra.contractLeft d (ι ℂ w) = algebraMap ℂ _ (d w) :=
        CliffordAlgebra.contractLeft_ι _ _ _
      have h₂ : CliffordAlgebra.contractLeft d (ι ℂ v * ι ℂ w) =
          d v • ι ℂ w - ι ℂ v * CliffordAlgebra.contractLeft d (ι ℂ w) :=
        CliffordAlgebra.contractLeft_ι_mul _ _ _
      rw [h₂, h₁, map_sub, map_smul, map_smul, Algebra.smul_def (d w), Algebra.commutes]
    have hd (p : Fin n × Fin n) : d (single p.1 p.2 1, 0) = mixedX z p.2 p.1 := by
      rw [show d = pairForm z from rfl, pairForm_apply]
      simp [trace_single_mul]
    rw [pairElement, Pi.sub_apply, Pi.sub_apply, Forms.single_apply_self,
      koszulOp_single_apply_empty, dualElement, map_sum]
    simp only [pairProduct_apply]
    rw [Finset.sum_congr rfl fun p _ => hc _ _, ← map_sum, ← map_sub]
    congr 1
    simp only [hd]
    refine Prod.ext ?_ ?_
    · simp [P, potentialVector, Prod.fst_sum]
    · simp only [N, potentialVector, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, smul_zero,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.sum_mul, Matrix.mul_sum, smul_sub,
        Finset.sum_sub_distrib, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_const_zero]
      abel
  · have h0 : mixedX z = 0 := by simp [mixedX, hX]
    simp [N, h0]

end FurtherNotions.OblomkovRozansky
