import Canon.Lemmas.LieSuper.Ladder.GlTensor
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Symmetric tensors of two matrices

The proof of the cubic relation for the rung operator uses the symmetric tensor of two matrices over
a super vector space, written as a family of coefficients with four indices.  It is the sum of the
tensor `x ⊗ y` and its image under the official exchange of the factors with the sign rule.

## Main results

* `superSwap_tmul`: the official exchange on homogeneous elements.
* `kronecker_superSwap`: the official exchange in coefficients.
* `symTen_eq`: the symmetric tensors agree.
-/

open scoped TensorProduct
open LieSuper.GlTensor

namespace Published2.Links.SymmetricTensor

variable {K : Type*} [Field K]

/-- The official exchange of the factors on homogeneous elements of a super vector space. -/
theorem superSwap_tmul {L : Type*} [AddCommGroup L] [Module K L] (𝓛 : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition 𝓛] {i j : ZMod 2} {u v : L} (hu : u ∈ 𝓛 i) (hv : v ∈ 𝓛 j) :
    TensorProduct.superSwap 𝓛 (u ⊗ₜ v) = (((-1 : ℤˣ) ^ (j * i) : ℤˣ) : ℤ) • (v ⊗ₜ[K] u) := by
  have hs {l : ZMod 2} {w : L} (hw : w ∈ 𝓛 l) : (DirectSum.decomposeLinearEquiv 𝓛).symm
      (DirectSum.lof K (ZMod 2) (fun i => 𝓛 i) l ⟨w, hw⟩) = w := by
    rw [LinearEquiv.symm_apply_eq, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem 𝓛 hw, DirectSum.lof_eq_of]
  simp only [TensorProduct.superSwap, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓛 hu,
    DirectSum.decompose_of_mem 𝓛 hv]
  rw [← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K, TensorProduct.gradedComm_of_tmul_of,
    Units.smul_def, map_zsmul, TensorProduct.congr_symm_tmul, hs hu, hs hv]

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ZMod 2)

/-- The official exchange of the factors, for the even and the odd matrices, exchanges the two
pairs of indices of the coefficients of a tensor and multiplies them by the sign of the two
matrix units. -/
theorem kronecker_superSwap (t : Matrix I I K ⊗[K] Matrix I I K) (i j k l : I) :
    kroneckerLinearEquiv I I I I K (TensorProduct.superSwap (Matrix.parityPart p) t) (i, k) (j, l) =
      LieSuper.sign K ((p i + p j) * (p k + p l)) *
        kroneckerLinearEquiv I I I I K t (k, i) (l, j) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Matrix.zero_apply, mul_zero]
  | add s t hs ht => simp only [map_add, Matrix.add_apply, hs, ht, mul_add]
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn (Matrix.parityPart (R := K) p) with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, Matrix.zero_apply, mul_zero]
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, map_add, Matrix.add_apply, hx, hx', mul_add]
    | @homogeneous m x =>
      induction y using DirectSum.Decomposition.inductionOn (Matrix.parityPart (R := K) p) with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, Matrix.zero_apply, mul_zero]
      | add y y' hy hy' =>
        simp only [TensorProduct.tmul_add, map_add, Matrix.add_apply, hy, hy', mul_add]
      | @homogeneous n y =>
        rw [superSwap_tmul _ x.2 y.2, map_zsmul]
        change (((-1 : ℤˣ) ^ (n * m) : ℤˣ) : ℤ) • (y.1 i j * x.1 k l) =
          LieSuper.sign K ((p i + p j) * (p k + p l)) * (x.1 k l * y.1 i j)
        by_cases hy : p i + p j = n
        · by_cases hx : p k + p l = m
          · rw [hx, hy, mul_comm (x.1 k l), zsmul_eq_mul]
            congr 1
            rcases ZMod.two_eq_zero_or_one (n * m) with h | h <;>
              simp [h, LieSuper.sign, ZMod.val_one]
          · rw [x.2 k l hx, mul_zero, zero_mul, mul_zero, smul_zero]
        · rw [y.2 i j hy, mul_zero, zero_mul, mul_zero, smul_zero]

/-- The symmetric tensor of the proofs, for all matrices over a super vector space, has the
coefficients of the tensor `x ⊗ y` plus its image under the official exchange of the factors with
the sign rule. -/
theorem symTen_eq (x y : Matrix I I K) (i j k l : I) :
    symTen p x y i j k l = kroneckerLinearEquiv I I I I K
      (x ⊗ₜ y + TensorProduct.superSwap (Matrix.parityPart p) (x ⊗ₜ y)) (i, k) (j, l) := by
  rw [map_add, Matrix.add_apply, kronecker_superSwap]
  rfl

end Published2.Links.SymmetricTensor
