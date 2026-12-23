/-
The relations of Jimbo's R-matrix over a commutative ring.
-/
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The relations of Jimbo's R-matrix

Jimbo's R-matrix `QuantumGroup.jimboRMatrix q N` on `V ⊗ V`, for a free module `V` of rank `N` over
a commutative ring and a unit `q`, satisfies the quadratic relation of the Hecke algebra and the
Yang–Baxter equation.  So do the operators by which it acts on neighbouring factors of a tensor
power of `V`.

## Main statements

* `Published.Hecke.adjacent_mul_self`: the quadratic relation.
* `Published.Hecke.jimboRMatrix_braid`: the braid relation.
-/

namespace Published.Hecke

open TensorProduct QuantumGroup

variable {R : Type*} [CommRing R] (q : Rˣ) {N : ℕ}

/-- The value of the R-matrix on the tensor of two basis vectors. -/
theorem jimboRMatrix_tmul (i j : Fin N) :
    jimboRMatrix q N (Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j) =
      if i = j then (q : R) • Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j
      else Pi.basisFun R (Fin N) j ⊗ₜ[R] Pi.basisFun R (Fin N) i +
        if j < i then
          ((q : R) - (q⁻¹ : Rˣ)) • Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j
        else 0 := by
  rw [← Module.Basis.tensorProduct_apply, jimboRMatrix, Module.Basis.constr_basis]
  simp only [Module.Basis.tensorProduct_apply]

theorem jimboRMatrix_tmul_self (i : Fin N) :
    jimboRMatrix q N (Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) i) =
      (q : R) • Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) i := by
  rw [jimboRMatrix_tmul, if_pos rfl]

theorem jimboRMatrix_tmul_of_lt {i j : Fin N} (h : i < j) :
    jimboRMatrix q N (Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j) =
      Pi.basisFun R (Fin N) j ⊗ₜ[R] Pi.basisFun R (Fin N) i := by
  rw [jimboRMatrix_tmul, if_neg h.ne, if_neg h.not_gt, add_zero]

theorem jimboRMatrix_tmul_of_gt {i j : Fin N} (h : j < i) :
    jimboRMatrix q N (Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j) =
      Pi.basisFun R (Fin N) j ⊗ₜ[R] Pi.basisFun R (Fin N) i +
        ((q : R) - (q⁻¹ : Rˣ)) • Pi.basisFun R (Fin N) i ⊗ₜ[R] Pi.basisFun R (Fin N) j := by
  rw [jimboRMatrix_tmul, if_neg h.ne', if_pos h]

/-- The R-matrix satisfies the quadratic relation of the Hecke algebra. -/
theorem jimboRMatrix_mul_self :
    jimboRMatrix q N * jimboRMatrix q N =
      ((q : R) - (q⁻¹ : Rˣ)) • jimboRMatrix q N + 1 := by
  have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
  refine ((Pi.basisFun R (Fin N)).tensorProduct (Pi.basisFun R (Fin N))).ext fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [jimboRMatrix_tmul_of_lt q h, jimboRMatrix_tmul_of_gt q h]
    module
  · rw [jimboRMatrix_tmul_self, map_smul, jimboRMatrix_tmul_self]
    match_scalars
    linear_combination hq
  · rw [jimboRMatrix_tmul_of_gt q h, map_add, map_smul, jimboRMatrix_tmul_of_gt q h,
      jimboRMatrix_tmul_of_lt q h]
    module

/-- The R-matrix satisfies the Yang–Baxter equation in its braid form. -/
theorem jimboRMatrix_braid :
    (TensorProduct.assoc R (Fin N → R) (Fin N → R) (Fin N → R)).conj
        ((jimboRMatrix q N).rTensor (Fin N → R)) * (jimboRMatrix q N).lTensor (Fin N → R) *
        (TensorProduct.assoc R (Fin N → R) (Fin N → R) (Fin N → R)).conj
          ((jimboRMatrix q N).rTensor (Fin N → R)) =
      (jimboRMatrix q N).lTensor (Fin N → R) *
        (TensorProduct.assoc R (Fin N → R) (Fin N → R) (Fin N → R)).conj
          ((jimboRMatrix q N).rTensor (Fin N → R)) * (jimboRMatrix q N).lTensor (Fin N → R) := by
  have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
  set A := (TensorProduct.assoc R (Fin N → R) (Fin N → R) (Fin N → R)).conj
    ((jimboRMatrix q N).rTensor (Fin N → R))
  set B := (jimboRMatrix q N).lTensor (Fin N → R)
  let e := Pi.basisFun R (Fin N)
  let t (i j k : Fin N) : (Fin N → R) ⊗[R] ((Fin N → R) ⊗[R] (Fin N → R)) :=
    e i ⊗ₜ[R] (e j ⊗ₜ[R] e k)
  have hA (i j k) : A (t i j k) = TensorProduct.assoc R (Fin N → R) (Fin N → R) (Fin N → R)
      (jimboRMatrix q N (e i ⊗ₜ[R] e j) ⊗ₜ[R] e k) := rfl
  have hB (i j k) : B (t i j k) = e i ⊗ₜ[R] jimboRMatrix q N (e j ⊗ₜ[R] e k) := rfl
  have A0 (i k) : A (t i i k) = (q : R) • t i i k := by
    rw [hA, jimboRMatrix_tmul_self, ← TensorProduct.smul_tmul', map_smul]
    rfl
  have A1 {i j} (h : j < i) (k) : A (t i j k) = t j i k + ((q : R) - (q⁻¹ : Rˣ)) • t i j k := by
    rw [hA, jimboRMatrix_tmul_of_gt q h, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      map_add, map_smul]
    rfl
  have A2 {i j} (h : i < j) (k) : A (t i j k) = t j i k := by
    rw [hA, jimboRMatrix_tmul_of_lt q h]
    rfl
  have B0 (i k) : B (t i k k) = (q : R) • t i k k := by
    rw [hB, jimboRMatrix_tmul_self, TensorProduct.tmul_smul]
  have B1 {j k} (h : k < j) (i) : B (t i j k) = t i k j + ((q : R) - (q⁻¹ : Rˣ)) • t i j k := by
    rw [hB, jimboRMatrix_tmul_of_gt q h, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  have B2 {j k} (h : j < k) (i) : B (t i j k) = t i k j := by rw [hB, jimboRMatrix_tmul_of_lt q h]
  generalize ((q⁻¹ : Rˣ) : R) = p at *
  refine (e.tensorProduct (e.tensorProduct e)).ext fun ⟨k, j, i⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
  change A (B (A (t k j i))) = B (A (B (t k j i)))
  rcases lt_trichotomy i j with h | rfl | h
  · rcases lt_trichotomy j k with h' | rfl | h'
    · have h'' := h.trans h'
      simp only [map_add, map_smul, A1 h, A1 h', A2 h', A1 h'', B1 h, B2 h, B1 h', B1 h'']
      module
    · simp only [map_add, map_smul, A0, B0, A1 h, B1 h, B2 h]
      match_scalars <;> first | ring1 | linear_combination (q - p) * hq
    · rcases lt_trichotomy i k with h'' | rfl | h''
      · simp only [map_add, map_smul, A1 h, B1 h, B2 h, A1 h', A2 h', B2 h', A1 h'', B1 h'']
        module
      · simp only [map_add, map_smul, A0, B0, A1 h, A2 h, B1 h, B2 h]
        module
      · simp only [map_add, map_smul, A1 h, B1 h, A2 h', B2 h', A2 h'', B2 h'']
  · rcases lt_trichotomy i k with h | rfl | h
    · simp only [map_add, map_smul, A0, B0, A1 h, A2 h, B1 h]
      match_scalars <;> first | ring1 | linear_combination (p - q) * hq
    · simp only [A0, B0, map_smul]
    · simp only [map_smul, A0, B0, A2 h, B2 h]
  · rcases lt_trichotomy j k with h' | rfl | h'
    · rcases lt_trichotomy i k with h'' | rfl | h''
      · simp only [map_add, map_smul, A2 h, B1 h, B2 h, A1 h', A2 h', B1 h', A1 h'', B1 h'']
        module
      · simp only [map_add, map_smul, A0, B0, A1 h, A2 h, B1 h, B2 h]
        module
      · simp only [map_add, map_smul, A2 h, B2 h, A1 h', B1 h', A2 h'', B2 h'']
    · simp only [map_smul, A0, B0, A2 h, B2 h]
    · have h'' := h'.trans h
      simp only [A2 h, B2 h, A2 h', B2 h', A2 h'', B2 h'']

/-- The R-matrix on two neighbouring factors of a tensor power satisfies the quadratic relation of
the Hecke algebra. -/
theorem adjacent_mul_self {n : ℕ} (i : Fin (n - 1)) :
    TensorPower.adjacentOperator R (Fin N → R) n i (jimboRMatrix q N) *
        TensorPower.adjacentOperator R (Fin N → R) n i (jimboRMatrix q N) =
      ((q : R) - (q⁻¹ : Rˣ)) • TensorPower.adjacentOperator R (Fin N → R) n i (jimboRMatrix q N) +
        1 := by
  simp only [TensorPower.adjacentOperator, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    ← TensorProduct.map_comp, LinearMap.comp_id]
  rw [← Module.End.mul_eq_comp, jimboRMatrix_mul_self, TensorProduct.map_add_left,
    TensorProduct.map_smul_left, map_add, map_smul, Module.End.one_eq_id, TensorProduct.map_id,
    LinearEquiv.conj_id, Module.End.one_eq_id]

end Published.Hecke
