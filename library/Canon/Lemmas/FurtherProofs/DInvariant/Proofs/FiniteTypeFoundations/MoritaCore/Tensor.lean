import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology

/-!
# The tensor of an automorphism that fixes the surface word

With `S` the function on the free group whose coboundary is `u ⊗ v - v ⊗ u`, the matrix
`α • S (α⁻¹ x) - S x` is additive in `x`, so it is the contraction of `ω(·, [x])` with a unique
triple tensor `tensor α`.  This is a crossed homomorphism; on the Torelli part it is twice
Johnson's homomorphism.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.pairing_tensor`: the property of the
  tensor.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.tensor_mul`: it is a crossed
  homomorphism.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.contractFirst_tensor`: its first
  contraction is `-2 k`. -/

open Matrix

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

variable {g : ℕ}

variable (g) in
/-- The triple tensors, a matrix for each value of the last index. -/
@[reducible] def Tens : Type := Fin g ⊕ Fin g → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ

/-- The contraction of the last index with `ω(·, x)`. -/
def pairing : Tens g →ₗ[ℤ] Vec g →ₗ[ℤ] Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  LinearMap.mk₂ ℤ (fun T x => ∑ r, omega (Pi.single r 1) x • T r)
    (fun T T' x => by simp [Finset.sum_add_distrib])
    (fun c T x => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => smul_comm _ c (T r))
    (fun T x x' => by simp [Finset.sum_add_distrib, add_smul])
    (fun c T x => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_assoc])

/-- The contraction against a first generator. -/
@[simp] theorem pairing_single_inl (T : Tens g) (i : Fin g) :
    pairing T (Pi.single (.inl i) 1) = -T (.inr i) := by
  simp [pairing, Fintype.sum_sum_type, Pi.single_apply]

/-- The contraction against a second generator. -/
@[simp] theorem pairing_single_inr (T : Tens g) (i : Fin g) :
    pairing T (Pi.single (.inr i) 1) = T (.inl i) := by
  simp [pairing, Fintype.sum_sum_type, Pi.single_apply]

/-- A tensor is determined by its contractions. -/
theorem eq_of_pairing_eq {T T' : Tens g}
    (h : ∀ a, pairing T (Pi.single a 1) = pairing T' (Pi.single a 1)) : T = T' := by
  funext a
  rcases a with i | i
  · simpa using h (.inr i)
  · simpa using h (.inl i)

/-- The action of a matrix on the three factors. -/
def act {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) : Tens g →ₗ[ℤ] Tens n where
  toFun T r := ∑ s, M r s • (M * T s * Mᵀ)
  map_add' T T' := by
    funext r
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    funext r
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm c]

/-- The contraction of a transformed tensor. -/
theorem pairing_act {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    {N : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℤ}
    (hMN : ∀ u v, omega (M *ᵥ u) v = omega u (N *ᵥ v)) (T : Tens g) (x : Vec n) :
    pairing (act M T) x = M * pairing T (N *ᵥ x) * Mᵀ := by
  have hs : ∀ s, omega (Pi.single s 1) (N *ᵥ x) = ∑ r, M r s * omega (Pi.single r 1) x := by
    intro s
    rw [← hMN, Matrix.mulVec_single_one, pi_eq_sum_univ' (M.col s), map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl
  simp only [pairing, act, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum,
    smul_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hs,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm]

/-- The adjoint of the action is the action of the inverse. -/
theorem omega_mulVec_left (α : wordStabilizer g) (u v : Vec g) :
    omega (classMatrix (α : Aut g) *ᵥ u) v = omega u (classMatrix (α : Aut g)⁻¹ *ᵥ v) := by
  conv_rhs => rw [← omega_mulVec α]
  rw [Matrix.mulVec_mulVec, ← classMatrix_mul, mul_inv_cancel, classMatrix_one, Matrix.one_mulVec]

/-- The matrix `α • S (α⁻¹ x) - S x`. -/
def displacement (α : Aut g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  classMatrix α * secondFun (α⁻¹ x) * (classMatrix α)ᵀ - secondFun x

/-- That matrix is additive in the word. -/
theorem displacement_additive (α : Aut g) (x y : FreeGroup (Fin g ⊕ Fin g)) :
    displacement α (x * y) = displacement α x + displacement α y := by
  simp only [displacement, map_mul, secondFun_mul, Matrix.mul_add, Matrix.add_mul,
    ← wedgeTensor_mulVec, cl_apply, Matrix.mulVec_mulVec, ← classMatrix_mul, mul_inv_cancel,
    classMatrix_one, Matrix.one_mulVec]
  abel

/-- The tensor of an automorphism. -/
def tensor (α : Aut g) : Tens g :=
  Sum.elim (fun i => displacement α (FreeGroup.of (.inr i)))
    fun i => -displacement α (FreeGroup.of (.inl i))

/-- **The property of the tensor.** -/
theorem pairing_tensor (α : Aut g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    pairing (tensor α) (cl x) = displacement α x := by
  rw [eq_sum_of_additive (displacement α) (displacement_additive α) x,
    eq_sum_of_additive (fun y => pairing (tensor α) (cl y)) (fun y z => by simp) x]
  exact Finset.sum_congr rfl fun a _ => by rcases a with i | i <;> simp [tensor]

/-- **The tensor is a crossed homomorphism.** -/
theorem tensor_mul (α β : wordStabilizer g) : tensor ((α * β : wordStabilizer g) : Aut g) =
    tensor (α : Aut g) + act (classMatrix (α : Aut g)) (tensor (β : Aut g)) := by
  refine eq_of_pairing_eq fun a => ?_
  rw [map_add, LinearMap.add_apply, pairing_act (omega_mulVec_left α), ← cl_of, ← cl_apply,
    pairing_tensor, pairing_tensor, pairing_tensor]
  simp only [displacement, Subgroup.coe_mul, classMatrix_mul, _root_.mul_inv_rev,
    MulAut.mul_apply, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The contraction of a matrix with the form. -/
def contractForm : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →ₗ[ℤ] ℤ where
  toFun A := ∑ p, ∑ q, omegaMatrix g p q * A p q
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- The contraction of a tensor of vectors. -/
theorem contractForm_vecMulVec (u v : Vec g) : contractForm (vecMulVec u v) = omega u v := by
  simp only [contractForm, omega_eq_dotProduct, dotProduct, Matrix.mulVec, vecMulVec_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The contraction of an antisymmetrised tensor of vectors. -/
theorem contractForm_wedgeTensor (u v : Vec g) :
    contractForm (wedgeTensor u v) = 2 * omega u v := by
  have h : wedgeTensor u v = vecMulVec u v - vecMulVec v u := rfl
  rw [h, map_sub, contractForm_vecMulVec, contractForm_vecMulVec, omega_swap u v]
  ring

/-- The contraction is invariant under the maps that preserve the form. -/
theorem contractForm_congr {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    (hM : ∀ u v, omega (M *ᵥ u) (M *ᵥ v) = omega u v)
    (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    contractForm (M * A * Mᵀ) = contractForm A := by
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB => rw [Matrix.mul_add, Matrix.add_mul, map_add, hA, hB, map_add]
  | h_std_basis p q c =>
    have h : (Matrix.single p q c : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) =
        vecMulVec (c • Pi.single p 1) (Pi.single q 1) := by
      ext i j
      by_cases hi : p = i <;> by_cases hj : q = j <;>
        simp [vecMulVec_apply, hi, hj, eq_comm]
    rw [h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
      contractForm_vecMulVec, contractForm_vecMulVec, hM]

/-- The second order function contracts to twice the function of the form. -/
theorem contractForm_secondFun (x : FreeGroup (Fin g ⊕ Fin g)) :
    contractForm (secondFun x) = 2 * formFun x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [secondFun, formFun]
  | of a => simp [secondFun, formFun]
  | inv_of a _ =>
    simp [secondFun, formFun, quadraticLift_inv, contractForm_wedgeTensor]
  | mul x y hx hy =>
    rw [secondFun_mul, map_add, map_add, hx, hy, contractForm_wedgeTensor, formFun_mul]
    ring

/-- The contraction of the first two indices. -/
def contractFirst (T : Tens g) : Vec g := fun r => contractForm (T r)

/-- **The first contraction of the tensor is `-2 k`.** -/
theorem contractFirst_tensor (α : wordStabilizer g) :
    contractFirst (tensor (α : Aut g)) = (-2 : ℤ) • crossed (α : Aut g) := by
  funext r
  rcases r with i | i <;>
    simp [contractFirst, tensor, displacement, map_sub, contractForm_congr (omega_mulVec α), contractForm_secondFun,
      crossed, dualVec] <;> ring

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
