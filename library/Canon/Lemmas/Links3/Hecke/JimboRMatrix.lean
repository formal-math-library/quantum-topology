import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Order

/-!
# Jimbo's R-matrix over a commutative ring

The quadratic relation and the Yang–Baxter equation of Jimbo's R-matrix, for an invertible element
`q` of any commutative ring, and operators on two neighbouring factors of a tensor power that
commute with an operator in every factor.
-/

open scoped TensorProduct

namespace Published3.JimboRMatrix

open QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- Jimbo's R-matrix on two basis vectors. -/
theorem apply_basis (a b : Fin N) :
    jimboRMatrix q N (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b) =
      if a = b then (q : k) • (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b)
      else Pi.basisFun k (Fin N) b ⊗ₜ[k] Pi.basisFun k (Fin N) a +
        if b < a then ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b) else 0 := by
  rw [← Module.Basis.tensorProduct_apply, jimboRMatrix, Module.Basis.constr_basis]
  simp [Module.Basis.tensorProduct_apply]

/-- Jimbo's R-matrix on a basis vector and itself. -/
theorem apply_self (a : Fin N) :
    jimboRMatrix q N (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) a) =
      (q : k) • (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) a) := by
  rw [apply_basis, if_pos rfl]

/-- Jimbo's R-matrix on two basis vectors in increasing order. -/
theorem apply_of_lt {a b : Fin N} (h : a < b) :
    jimboRMatrix q N (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b) =
      Pi.basisFun k (Fin N) b ⊗ₜ[k] Pi.basisFun k (Fin N) a := by
  rw [apply_basis, if_neg h.ne, if_neg h.not_gt, add_zero]

/-- Jimbo's R-matrix on two basis vectors in decreasing order. -/
theorem apply_of_gt {a b : Fin N} (h : b < a) :
    jimboRMatrix q N (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b) =
      Pi.basisFun k (Fin N) b ⊗ₜ[k] Pi.basisFun k (Fin N) a +
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) b) := by
  rw [apply_basis, if_neg h.ne', if_pos h]

/-- The quadratic relation `R² = (q - q⁻¹) R + 1` of Jimbo's R-matrix. -/
theorem mul_self :
    jimboRMatrix q N * jimboRMatrix q N =
      ((q : k) - ((q⁻¹ : kˣ) : k)) • jimboRMatrix q N + 1 := by
  refine ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).ext ?_
  rintro ⟨a, b⟩
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply]
  rcases lt_trichotomy a b with h | h | h
  · simp only [apply_of_lt q h, apply_of_gt q h]
    module
  · subst h
    simp only [apply_self, map_smul]
    linear_combination (norm := module)
      hq • (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) a)
  · simp only [apply_of_lt q h, apply_of_gt q h, map_add, map_smul]
    module

/-- The Yang–Baxter equation of Jimbo's R-matrix. -/
theorem yangBaxter :
    (TensorProduct.assoc k (Fin N → k) (Fin N → k) (Fin N → k)).conj
          ((jimboRMatrix q N).rTensor (Fin N → k)) *
        (jimboRMatrix q N).lTensor (Fin N → k) *
        (TensorProduct.assoc k (Fin N → k) (Fin N → k) (Fin N → k)).conj
          ((jimboRMatrix q N).rTensor (Fin N → k)) =
      (jimboRMatrix q N).lTensor (Fin N → k) *
        (TensorProduct.assoc k (Fin N → k) (Fin N → k) (Fin N → k)).conj
          ((jimboRMatrix q N).rTensor (Fin N → k)) *
        (jimboRMatrix q N).lTensor (Fin N → k) := by
  refine ((Pi.basisFun k (Fin N)).tensorProduct
    ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N)))).ext ?_
  rintro ⟨a, b, c⟩
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
    rcases lt_trichotomy a c with h3 | h3 | h3
  all_goals first
    | (exfalso; order)
    | (subst_vars
       simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        apply_self, apply_of_lt, apply_of_gt, TensorProduct.assoc_tmul, TensorProduct.add_tmul,
        TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add,
        map_smul, *]
       try (match_scalars <;> first
        | ring1
        | linear_combination ((q : k) - ((q⁻¹ : kˣ) : k)) * hq
        | linear_combination -((q : k) - ((q⁻¹ : kˣ) : k)) * hq))

/-- An operator on `W ⊗ W` that commutes with `g ⊗ g` acts on two neighbouring factors of a tensor
power by an operator that commutes with `g` in every factor. -/
theorem adjacentOperator_commute_map {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}
    (i : Fin (n - 1)) (X : Module.End k (W ⊗[k] W)) (g : Module.End k W)
    (hX : X ∘ₗ TensorProduct.map g g = TensorProduct.map g g ∘ₗ X) :
    TensorPower.adjacentOperator k W n i X * PiTensorProduct.map (fun _ => g) =
      PiTensorProduct.map (fun _ => g) * TensorPower.adjacentOperator k W n i X := by
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have hab : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  have hins : ∀ (f : Fin n → W) z, PiTensorProduct.map (fun _ => g)
      (TensorPower.insertTwo hab f z) =
        TensorPower.insertTwo hab (fun m => g (f m)) (TensorProduct.map g g z) := by
    intro f z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorPower.insertTwo_tmul, TensorPower.insertTwo_tmul,
        PiTensorProduct.map_tprod]
      congr 1
      funext m
      simp only [Function.update_apply]
      split_ifs <;> rfl
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, PiTensorProduct.map_tprod,
    TensorPower.adjacentOperator_tprod i hab rfl rfl, hins, ← TensorProduct.map_tmul]
  exact congrArg _ (LinearMap.congr_fun hX _)

end Published3.JimboRMatrix
