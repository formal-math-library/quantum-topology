/-
Two-tensors built from two group-like involutions of a commutative Hopf algebra:
test objects for universal R-matrices, stated in Mathlib's vocabulary alone.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The bicharacter tensor of two group-like involutions

Let `A` be a commutative Hopf algebra over `k` and let `a`, `b` be elements of `A`. We study
`T = 1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b` in `A ⊗[k] A`. When `a` and `b` are group-like and square
to `1`, the tensor `T` satisfies, up to the scalar `2`, the identities of a universal
R-matrix; when `2` is invertible, `R = ½ T` satisfies them exactly. For `a = b = g` in the
group algebra of a group of order two this is the non-trivial triangular structure on
`k[ℤ/2]`; for independent `a`, `b` it is the R-matrix of the quantum double of `ℤ/2`.

Every statement is phrased with Mathlib's maps (`Algebra.TensorProduct.map`,
`Algebra.TensorProduct.includeLeft`, …).
-/

open TensorProduct

namespace Hopf

namespace Bicharacter

variable (k : Type*) {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- The two-tensor `1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b`. -/
def tensor (a b : A) : A ⊗[k] A :=
  (1 : A) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] b + a ⊗ₜ[k] (1 : A) - a ⊗ₜ[k] b

/-- The normalised two-tensor `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`, when `2` is invertible. -/
def rMatrix [Invertible (2 : k)] (a b : A) : A ⊗[k] A :=
  (⅟2 : k) • tensor k a b

variable {k}

/-- If `a` and `b` square to `1` then `T * T = 4`. -/
theorem tensor_mul_self (a b : A) (ha : a * a = 1) (hb : b * b = 1) :
    tensor k a b * tensor k a b = 4 := by
  have hX : (a ⊗ₜ[k] (1 : A)) * (a ⊗ₜ[k] (1 : A)) = 1 := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, ha, Algebra.TensorProduct.one_def]
  have hY : ((1 : A) ⊗ₜ[k] b) * ((1 : A) ⊗ₜ[k] b) = 1 := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, hb, Algebra.TensorProduct.one_def]
  have e : tensor k a b =
      1 + (1 : A) ⊗ₜ[k] b + a ⊗ₜ[k] (1 : A) - (a ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] b) := by
    simp [tensor, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  rw [e]
  generalize a ⊗ₜ[k] (1 : A) = X at hX ⊢
  generalize (1 : A) ⊗ₜ[k] b = Y at hY ⊢
  linear_combination (1 - 2 * Y + Y ^ 2) * hX + (2 - 2 * X) * hY

/-- The flip of the tensor of `(a, b)` is the tensor of `(b, a)`. -/
theorem comm_tensor (a b : A) : TensorProduct.comm k A A (tensor k a b) = tensor k b a := by
  simp only [tensor, map_add, map_sub, TensorProduct.comm_tmul]
  abel

/-- The value of `α ⊗ β ↦ α ⊗ 1 ⊗ β` on the tensor. -/
theorem map_includeLeft_tensor (a b : A) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) (tensor k a b) =
      1 + ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b + ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) -
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) := by
  simp only [tensor, map_add, map_sub, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.one_def]

/-- The value of `α ⊗ β ↦ 1 ⊗ α ⊗ β` on the tensor. -/
theorem map_includeRight_tensor (a b : A) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) (tensor k a b) =
      1 + ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b + (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) -
        (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) := by
  simp only [tensor, map_add, map_sub, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.one_def]

/-- The value of `α ⊗ β ↦ α ⊗ β ⊗ 1` on the tensor. -/
theorem includeLeft_tensor (a b : A) :
    (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) (tensor k a b) =
      1 + (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) + ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) -
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) := by
  simp only [tensor, map_add, map_sub, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.one_def]

/-- First hexagon identity up to the scalar `2`: `2 (Δ ⊗ id) T = T₁₃ T₂₃`, for `a` group-like
and `b` an involution. -/
theorem rTensor_comul_tensor {a b : A} (ha : IsGroupLikeElem k a) (hb : b * b = 1) :
    2 * (Coalgebra.comul (R := k) (A := A)).rTensor A (tensor k a b) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (tensor k a b) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (tensor k a b) := by
  have hZ : (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) * (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) = 1 := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, hb, Algebra.TensorProduct.one_def]
  have e1 : (Coalgebra.comul (R := k) (A := A)).rTensor A (tensor k a b) =
      1 + ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b +
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) -
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) *
          (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) := by
    simp only [tensor, map_add, map_sub, LinearMap.rTensor_tmul, Bialgebra.comul_one,
      ha.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.TensorProduct.one_def]
  rw [e1, map_includeLeft_tensor, map_includeRight_tensor]
  generalize ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b = Z at hZ ⊢
  generalize (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) = X1
  generalize ((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A) = X2
  linear_combination (-1 + X1 - X1 * X2 + X2) * hZ

/-- Second hexagon identity up to the scalar `2`: `2 (id ⊗ Δ) T = T₁₃ T₁₂`, for `a` an
involution and `b` group-like. -/
theorem lTensor_comul_tensor {a b : A} (ha : a * a = 1) (hb : IsGroupLikeElem k b) :
    2 * (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A (tensor k a b)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (tensor k a b) *
        (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A)
          (tensor k a b) := by
  have hX : ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) = 1 := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, ha, Algebra.TensorProduct.one_def]
  have e1 : (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A (tensor k a b)) =
      1 + (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) +
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) -
        ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) *
          (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b) := by
    simp only [tensor, map_add, map_sub, LinearMap.lTensor_tmul, Bialgebra.comul_one,
      hb.comul_eq_tmul_self, TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, Algebra.TensorProduct.one_def]
  rw [e1, map_includeLeft_tensor, includeLeft_tensor]
  generalize ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b = Z
  generalize (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) = X at hX ⊢
  generalize ((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A) = Y2
  linear_combination (-1 + Y2 - Y2 * Z + Z) * hX

/-- The map `α ⊗ β ↦ S(β) α` sends the tensor to `1 + S(b) + a - S(b) a`. -/
theorem mul'_comm_lTensor_antipode_tensor (a b : A) :
    LinearMap.mul' k A (TensorProduct.comm k A A
        ((HopfAlgebra.antipode k).lTensor A (tensor k a b))) =
      1 + HopfAlgebra.antipode k b + a - HopfAlgebra.antipode k b * a := by
  simp [tensor]

section Normalised

variable [Invertible (2 : k)]

/-- In a `k`-algebra, an identity `2 L = P Q` gives `½ L = (½ P) (½ Q)`. -/
theorem invOf_two_smul_eq_mul {B : Type*} [Ring B] [Algebra k B] {L P Q : B}
    (h : 2 * L = P * Q) : (⅟2 : k) • L = ((⅟2 : k) • P) * ((⅟2 : k) • Q) := by
  rw [smul_mul_smul_comm, ← h, two_mul, ← two_smul k L, smul_smul, mul_assoc, invOf_mul_self,
    mul_one]

/-- If `a` and `b` square to `1` then `R * R = 1`. -/
theorem rMatrix_mul_self (a b : A) (ha : a * a = 1) (hb : b * b = 1) :
    rMatrix k a b * rMatrix k a b = 1 := by
  have h4 : (4 : A ⊗[k] A) = (2 : k) • ((2 : k) • (1 : A ⊗[k] A)) := by
    rw [two_smul, two_smul]; norm_num
  have hk : (⅟2 : k) * ⅟2 * 2 * 2 = 1 := by
    rw [mul_assoc, mul_mul_mul_comm, invOf_mul_self, one_mul]
  rw [rMatrix, smul_mul_smul_comm, tensor_mul_self a b ha hb, h4, smul_smul, smul_smul, hk,
    one_smul]

/-- The flip of the normalised tensor of `(a, b)` is the normalised tensor of `(b, a)`. -/
theorem comm_rMatrix (a b : A) : TensorProduct.comm k A A (rMatrix k a b) = rMatrix k b a := by
  rw [rMatrix, map_smul, comm_tensor, rMatrix]

/-- First hexagon identity: `(Δ ⊗ id) R = R₁₃ R₂₃`, for `a` group-like and `b` an
involution. -/
theorem rTensor_comul_rMatrix {a b : A} (ha : IsGroupLikeElem k a) (hb : b * b = 1) :
    (Coalgebra.comul (R := k) (A := A)).rTensor A (rMatrix k a b) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (rMatrix k a b) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (rMatrix k a b) := by
  simp only [rMatrix, map_smul]
  exact invOf_two_smul_eq_mul (rTensor_comul_tensor ha hb)

/-- Second hexagon identity: `(id ⊗ Δ) R = R₁₃ R₁₂`, for `a` an involution and `b`
group-like. -/
theorem lTensor_comul_rMatrix {a b : A} (ha : a * a = 1) (hb : IsGroupLikeElem k b) :
    (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A (rMatrix k a b)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (rMatrix k a b) *
        (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A)
          (rMatrix k a b) := by
  simp only [rMatrix, map_smul]
  exact invOf_two_smul_eq_mul (lTensor_comul_tensor ha hb)

/-- The map `α ⊗ β ↦ S(β) α` sends the normalised tensor to `½ (1 + S(b) + a - S(b) a)`. -/
theorem mul'_comm_lTensor_antipode_rMatrix (a b : A) :
    LinearMap.mul' k A (TensorProduct.comm k A A
        ((HopfAlgebra.antipode k).lTensor A (rMatrix k a b))) =
      (⅟2 : k) • (1 + HopfAlgebra.antipode k b + a - HopfAlgebra.antipode k b * a) := by
  rw [rMatrix, map_smul, map_smul, map_smul, mul'_comm_lTensor_antipode_tensor]

end Normalised

end Bicharacter

end Hopf
