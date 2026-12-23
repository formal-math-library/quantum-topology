/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeneralLinearTwoBorel

/-!
# The diagonal torus of `GL₂` is not normal

The subgroup of the diagonal matrices of `GL₂` is not normal: a diagonal matrix with two
different diagonal entries has a conjugate that is not diagonal.  Over the field with two
elements the diagonal torus has no rational point but the unit, so this cannot be seen on the
points with values in the base field.

* `HopfPoint.GLTwo.exists_conj_notMem_diag`: over an infinite field, a point of the diagonal
  torus and a conjugate of it outside the torus.
* `HopfPoint.GLTwo.conj_apply_eq_zero_of_mem_map_diag_two`: over the field with two elements,
  every conjugate of a rational point of the diagonal torus by a rational point of `GL₂` lies
  in the torus.
-/

open scoped TensorProduct

open WithConv

namespace HopfPoint

namespace GLTwo

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The diagonal torus of `GL₂` is not normal: over an infinite field `L` the diagonal matrix
`(t, 0; 0, 1)` with `t ≠ 1` is conjugated by `(1, 1; 0, 1)` to the matrix `(t, 1 - t; 0, 1)`,
which is not diagonal. -/
theorem exists_conj_notMem_diag (L : Type*) [Field L] [Algebra K L] [Infinite L] :
    ∃ g h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] L))ˣ,
      (∀ b ∈ (entryIdeal k (fun i j => i = j)).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
        h.val.ofConv b = 0) ∧
      ¬∀ b ∈ (entryIdeal k (fun i j => i = j)).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
        (g * h * g⁻¹).val.ofConv b = 0 := by
  obtain ⟨t, ht0, ht2⟩ := MatrixTwo.exists_ne_zero_sq_ne_one L
  have ht1 : t ≠ 1 := fun h => ht2 (by rw [h, one_pow])
  refine ⟨ofAlgHom (ofMatrix (k := k) (K := K) (R := L) (MatrixTwo.mk 1 1 0 1 (by simp))),
    ofAlgHom (ofMatrix (k := k) (K := K) (R := L) (MatrixTwo.mk t 0 0 1 (by simpa using ht0))),
    (forall_mem_map_entryIdeal_iff _).2 fun i j hij => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ofAlgHom_apply] at hij ⊢
  · have h1 := (forall_mem_map_entryIdeal_iff _).1 h 0 1 (by decide)
    have h2 : (matrixHom (k := k) (K := K) (R := L)
        (ofAlgHom (ofMatrix (k := k) (K := K) (R := L) (MatrixTwo.mk 1 1 0 1 (by simp))) *
          ofAlgHom (ofMatrix (k := k) (K := K) (R := L)
            (MatrixTwo.mk t 0 0 1 (by simpa using ht0))) *
          (ofAlgHom (ofMatrix (k := k) (K := K) (R := L)
            (MatrixTwo.mk 1 1 0 1 (by simp))))⁻¹)).val 0 1 = 0 := h1
    rw [map_mul, map_mul, map_inv, matrixHom_ofAlgHom_ofMatrix,
      matrixHom_ofAlgHom_ofMatrix] at h2
    have key : ((MatrixTwo.mk (1 : L) 1 0 1 (by simp)) * MatrixTwo.mk t 0 0 1 (by simpa using ht0) *
        (MatrixTwo.mk (1 : L) 1 0 1 (by simp))⁻¹).val * (MatrixTwo.mk (1 : L) 1 0 1 (by simp)).val =
        (MatrixTwo.mk (1 : L) 1 0 1 (by simp)).val *
          (MatrixTwo.mk t 0 0 1 (by simpa using ht0)).val := by
      rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
    have k00 := congrFun (congrFun key 0) 0
    have k01 := congrFun (congrFun key 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, MatrixTwo.val_mk, h2] at k00 k01
    simp at k00 k01
    exact ht1 (k00.symm.trans k01)

/-- Over the field with two elements the only rational point of the diagonal torus of `GL₂` is
the unit, so every conjugate of a rational point of the torus by a rational point of `GL₂` is a
point of the torus. -/
theorem conj_apply_eq_zero_of_mem_map_diag_two
    (g h : (WithConv (ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2))ˣ)
    (hh : ∀ b ∈ (entryIdeal (ZMod 2) (fun i j => i = j)).map
      (Algebra.TensorProduct.includeRight :
        GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)), h.val.ofConv b = 0) :
    ∀ b ∈ (entryIdeal (ZMod 2) (fun i j => i = j)).map
      (Algebra.TensorProduct.includeRight :
        GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)),
      (g * h * g⁻¹).val.ofConv b = 0 := by
  have hd := (forall_mem_map_entryIdeal_iff h.val.ofConv).1 hh
  have h01 : (matrixHom h).val 0 1 = 0 := hd 0 1 (by decide)
  have h10 : (matrixHom h).val 1 0 = 0 := hd 1 0 (by decide)
  have hdet := MatrixTwo.det_ne_zero (matrixHom h)
  rw [h01, h10] at hdet
  have hdiag : (matrixHom h).val 0 0 = 1 ∧ (matrixHom h).val 1 1 = 1 := by
    revert hdet
    generalize (matrixHom h).val 0 0 = a
    generalize (matrixHom h).val 1 1 = d
    revert a d
    decide
  have h1 : h = 1 := matrixHom_injective (Units.ext (by
    ext i j
    rw [map_one, Units.val_one, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · exact hdiag.1
    · exact h01
    · exact h10
    · exact hdiag.2))
  rw [h1, mul_one, mul_inv_cancel]
  exact (forall_mem_map_entryIdeal_iff _).2 fun i j _ => one_apply_one_tmul_x i j

end GLTwo

end HopfPoint
