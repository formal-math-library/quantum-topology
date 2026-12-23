/-
Universal R-matrices of commutative cocommutative Hopf algebras: the R-matrix of a pair of
group-like involutions, and products of universal R-matrices.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Tactic.LinearCombination

/-!
# Sign R-matrices

Let `A` be a commutative and cocommutative Hopf algebra over `ℂ`.

* `Hopf.signTensor s t`: the two-tensor `½(1 ⊗ 1 + 1 ⊗ t + s ⊗ 1 - s ⊗ t)`.
* `Hopf.isUniversalRMatrix_signTensor`: for group-like elements `s`, `t` with `s² = t² = 1` it
  is a universal R-matrix.
* `Hopf.IsUniversalRMatrix.mul_of_comm`, `Hopf.isUniversalRMatrix_prod`: products of universal
  R-matrices of `A` are universal R-matrices; `Hopf.isUniversalRMatrix_one`: so is `1`.
-/

open TensorProduct

namespace Hopf

variable {A : Type*} [CommRing A] [HopfAlgebra ℂ A]

/-- The two-tensor `½(1 ⊗ 1 + 1 ⊗ t + s ⊗ 1 - s ⊗ t)`. -/
noncomputable def signTensor (s t : A) : A ⊗[ℂ] A :=
  algebraMap ℂ (A ⊗[ℂ] A) 2⁻¹ * (1 + (1 : A) ⊗ₜ[ℂ] t + s ⊗ₜ[ℂ] (1 : A) - s ⊗ₜ[ℂ] t)

/-- For `s` and `t` with `s * s = 1` and `t * t = 1`, the square of the two-tensor `signTensor s t`
is `1`. -/
theorem signTensor_mul_self {s t : A} (hs : s * s = 1) (ht : t * t = 1) :
    signTensor s t * signTensor s t = 1 := by
  have hS : (s ⊗ₜ[ℂ] (1 : A)) * (s ⊗ₜ[ℂ] (1 : A)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hs, mul_one, Algebra.TensorProduct.one_def]
  have hT : ((1 : A) ⊗ₜ[ℂ] t) * ((1 : A) ⊗ₜ[ℂ] t) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ht, mul_one, Algebra.TensorProduct.one_def]
  have hST : s ⊗ₜ[ℂ] t = (s ⊗ₜ[ℂ] (1 : A)) * ((1 : A) ⊗ₜ[ℂ] t) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h2 : algebraMap ℂ (A ⊗[ℂ] A) 2⁻¹ * algebraMap ℂ (A ⊗[ℂ] A) 2⁻¹ * 4 = 1 := by
    rw [← map_mul, ← map_ofNat (algebraMap ℂ (A ⊗[ℂ] A)) 4, ← map_mul,
      ← map_one (algebraMap ℂ (A ⊗[ℂ] A))]
    congr 1
    norm_num
  rw [signTensor, hST]
  generalize s ⊗ₜ[ℂ] (1 : A) = S at hS ⊢
  generalize (1 : A) ⊗ₜ[ℂ] t = T at hT ⊢
  generalize algebraMap ℂ (A ⊗[ℂ] A) 2⁻¹ = c at h2 ⊢
  linear_combination c * c * (1 + S ^ 2 - 2 * S) * hT + c * c * (2 - 2 * T) * hS + h2

/-- The polynomial identity behind the two hexagon identities of a sign R-matrix. -/
theorem signTensor_aux {B : Type*} [CommRing B] (c X Y Z : B) (hc : c * c * 2 = c)
    (hZ : Z * Z = 1) :
    c * (1 + Z + X * Y - X * Y * Z) = c * (1 + Z + X - X * Z) * (c * (1 + Z + Y - Y * Z)) := by
  linear_combination -(1 + Z + X * Y - X * Y * Z) * hc - c * c * (1 - Y - X + X * Y) * hZ

/-- For group-like elements `s` and `t` with `s * s = 1` and `t * t = 1` of a commutative and
cocommutative Hopf algebra over `ℂ`, the two-tensor `signTensor s t` is a universal R-matrix. -/
theorem isUniversalRMatrix_signTensor [Coalgebra.IsCocomm ℂ A] {s t : A}
    (hs : IsGroupLikeElem ℂ s) (ht : IsGroupLikeElem ℂ t) (hs2 : s * s = 1) (ht2 : t * t = 1) :
    IsUniversalRMatrix ℂ (signTensor s t) where
  isUnit := IsUnit.of_mul_eq_one _ (signTensor_mul_self hs2 ht2)
  mul_comul x := by rw [Coalgebra.comm_comul, mul_comm]
  comul_fst := by
    have hc : algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ * algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ * 2 =
        algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ := by
      rw [← map_mul, ← map_ofNat (algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A)) 2, ← map_mul]
      congr 1
      norm_num
    have hZ : (((1 : A) ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] t) * (((1 : A) ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] t) = 1 := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ht2, mul_one, Algebra.TensorProduct.one_def]
    have key := signTensor_aux (algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹)
      ((s ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] (1 : A)) (((1 : A) ⊗ₜ[ℂ] s) ⊗ₜ[ℂ] (1 : A))
      (((1 : A) ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] t) hc hZ
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at key
    change Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ A) (AlgHom.id ℂ A)
      (signTensor s t) = _
    rw [signTensor]
    simp only [map_mul, AlgHom.commutes, map_add, map_sub, map_one,
      Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, hs.comul_eq_tmul_self,
      leg13, leg23, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.one_def]
    exact key
  comul_snd := by
    have hc : algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ * algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ * 2 =
        algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹ := by
      rw [← map_mul, ← map_ofNat (algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A)) 2, ← map_mul]
      congr 1
      norm_num
    have hX : ((s ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] (1 : A)) * ((s ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] (1 : A)) = 1 := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, hs2, mul_one, Algebra.TensorProduct.one_def]
    have key := signTensor_aux (algebraMap ℂ ((A ⊗[ℂ] A) ⊗[ℂ] A) 2⁻¹)
      (((1 : A) ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] t) (((1 : A) ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] (1 : A))
      ((s ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] (1 : A)) hc hX
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at key
    change (Algebra.TensorProduct.assoc ℂ ℂ ℂ A A A).symm
      (Algebra.TensorProduct.map (AlgHom.id ℂ A) (Bialgebra.comulAlgHom ℂ A) (signTensor s t)) = _
    rw [signTensor]
    simp only [map_mul, AlgHom.commutes, AlgEquiv.commutes, map_add, map_sub, map_one,
      Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, ht.comul_eq_tmul_self,
      leg13, leg12, Algebra.TensorProduct.includeLeft_apply,
      AlgHom.coe_id, id_eq, Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.assoc_symm_tmul]
    simp only [← Algebra.TensorProduct.one_def] at key ⊢
    linear_combination key

section Products

variable {k B : Type*} [CommRing k] [CommRing B] [HopfAlgebra k B]

/-- In a cocommutative Hopf algebra the two-tensor `1` is a universal R-matrix. -/
theorem isUniversalRMatrix_one [Coalgebra.IsCocomm k B] : IsUniversalRMatrix k (1 : B ⊗[k] B) where
  isUnit := isUnit_one
  mul_comul x := by rw [Coalgebra.comm_comul, mul_comm]
  comul_fst := by
    change Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k B) 1 = _
    rw [map_one, map_one, map_one, mul_one]
  comul_snd := by
    change (Algebra.TensorProduct.assoc k k k B B B).symm
      (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k B) 1) = _
    rw [map_one, map_one, map_one, map_one, mul_one]

/-- In a commutative Hopf algebra the product of two universal R-matrices is a universal
R-matrix. -/
theorem IsUniversalRMatrix.mul_of_comm {R R' : B ⊗[k] B} (h : IsUniversalRMatrix k R)
    (h' : IsUniversalRMatrix k R') : IsUniversalRMatrix k (R * R') where
  isUnit := h.isUnit.mul h'.isUnit
  mul_comul x := by rw [mul_assoc, h'.mul_comul, mul_left_comm]
  comul_fst := by
    have h1 : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k B) R = _ :=
      h.comul_fst
    have h2 : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k B) R' = _ :=
      h'.comul_fst
    change Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k B) (R * R') = _
    rw [map_mul, map_mul, map_mul, h1, h2, mul_mul_mul_comm]
  comul_snd := by
    have h1 : (Algebra.TensorProduct.assoc k k k B B B).symm
        (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k B) R) = _ :=
      h.comul_snd
    have h2 : (Algebra.TensorProduct.assoc k k k B B B).symm
        (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k B) R') = _ :=
      h'.comul_snd
    change (Algebra.TensorProduct.assoc k k k B B B).symm
      (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k B) (R * R')) = _
    rw [map_mul, map_mul, map_mul, map_mul, h1, h2, mul_mul_mul_comm]

/-- In a commutative and cocommutative Hopf algebra a finite product of universal R-matrices is
a universal R-matrix. -/
theorem isUniversalRMatrix_prod [Coalgebra.IsCocomm k B] {ι : Type*} (s : Finset ι)
    (R : ι → B ⊗[k] B) (h : ∀ i ∈ s, IsUniversalRMatrix k (R i)) :
    IsUniversalRMatrix k (∏ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUniversalRMatrix_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul_of_comm
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Products

end Hopf
