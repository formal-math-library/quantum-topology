/-
The period matrix of another symplectic basis of cycles.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Modular
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The period matrix of another symplectic basis of cycles

A symmetric matrix with positive definite imaginary part stays one under a change of the basis of
cycles, and the vector `b - τ a` of the integrals `a` and `b` of a one-form over the cycles is
multiplied by the factor of the Abel map.

## Main results

* `SymplecticGroup.isSymm_modularPeriodMatrix`, `SymplecticGroup.posDef_modularPeriodMatrix`: the
  new period matrix.
* `SymplecticGroup.abelFactor_mulVec`: the integrals of a one-form.
-/

open Matrix SymplecticGroup
open scoped ComplexOrder

noncomputable section

/-- A positive definite real matrix is positive definite as a complex one. -/
theorem Matrix.PosDef.map_ofReal {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    (S.map Complex.ofReal).PosDef := by
  have hs : ∀ i j, S j i = S i j := fun i j => by simpa using congrFun₂ hS.isHermitian i j
  refine .of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    simp [hs i j]
  have h₀ : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ S *ᵥ x := fun x => by
    simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
  have e : star v ⬝ᵥ S.map Complex.ofReal *ᵥ v = (((fun i => (v i).re) ⬝ᵥ S *ᵥ (fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ S *ᵥ (fun i => (v i).im) : ℝ) : ℂ) := by
    have hc : ∑ i, ∑ j, S i j * ((v i).re * (v j).im - (v i).im * (v j).re) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
    have hc' := congrArg (fun z : ℝ => (z : ℂ) * Complex.I) hc
    simp only [Complex.ofReal_zero, zero_mul] at hc'
    refine Eq.trans ?_ (add_zero _)
    rw [← hc']
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_add,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply Complex.ext
    · simp
    · simp
      ring
  rw [e, Complex.zero_lt_real]
  by_cases h : (fun i => (v i).re) = 0
  · have h' : (fun i => (v i).im) ≠ 0 := fun h' =>
      hv (funext fun i => Complex.ext (congrFun h i) (congrFun h' i))
    exact add_pos_of_nonneg_of_pos (h₀ _) (by simpa using hS.dotProduct_mulVec_pos h')
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos h) (h₀ _)

namespace SymplecticGroup

variable {g : ℕ} (M : symplecticGroup (Fin g) ℤ)

/-- The relations between the blocks of a symplectic matrix. -/
theorem delta_relations :
    deltaAB M * (deltaAA M)ᵀ = deltaAA M * (deltaAB M)ᵀ ∧
      deltaBB M * (deltaBA M)ᵀ = deltaBA M * (deltaBB M)ᵀ ∧
      deltaBB M * (deltaAA M)ᵀ - deltaBA M * (deltaAB M)ᵀ = 1 ∧
      deltaAA M * (deltaBB M)ᵀ - deltaAB M * (deltaBA M)ᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.1 (SymplecticGroup.map_mem M.2 (Int.castRingHom ℂ))
  have e : (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom ℂ) =
      fromBlocks (deltaAA M) (deltaAB M) (deltaBA M) (deltaBB M) := by
    rw [← fromBlocks_toBlocks ((M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map _)]
    rfl
  rw [e, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  simp only [mul_zero, mul_neg, mul_one, zero_add, add_zero, neg_mul] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) h₁
  · linear_combination (norm := noncomm_ring) h₄
  · linear_combination (norm := noncomm_ring) h₃
  · linear_combination (norm := noncomm_ring) -h₂

/-- The blocks of a symplectic matrix and two symmetric matrices. -/
theorem period_relation (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (deltaBB M - τ * deltaAB M) * (-(deltaBA M)ᵀ + (deltaAA M)ᵀ * σ) -
      (-deltaBA M + τ * deltaAA M) * ((deltaBB M)ᵀ - (deltaAB M)ᵀ * σ) = σ - τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := delta_relations M
  linear_combination (norm := noncomm_ring) -h₂ + h₃ * σ - τ * h₄ - τ * h₁ * σ

variable {τ : Matrix (Fin g) (Fin g) ℂ}

/-- A symmetric matrix minus its conjugate transpose is `2i` times its imaginary part. -/
theorem sub_conjTranspose (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * Complex.I) • (τ.map Complex.im).map Complex.ofReal := by
  ext i j
  have h : τ j i = τ i j := hτ.apply i j
  rw [Matrix.sub_apply, conjTranspose_apply, h]
  exact Complex.ext (by simp) (by simp; ring)

/-- The denominators of a modular transformation and their adjoints. -/
theorem abelFactor_relation :
    (-deltaBA M + τ * deltaAA M) * (deltaBB M - τ * deltaAB M)ᴴ -
      (deltaBB M - τ * deltaAB M) * (-deltaBA M + τ * deltaAA M)ᴴ = τ - τᴴ := by
  have h := period_relation M τᴴ τ
  have e : ∀ A : Matrix (Fin g) (Fin g) ℤ, (A.map (Int.cast : ℤ → ℂ))ᴴ = (A.map Int.cast)ᵀ :=
    fun A => by ext i j; simp
  rw [conjTranspose_sub, conjTranspose_add, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul,
    deltaBB, deltaAB, deltaBA, deltaAA, e, e, e, e]
  simp only [deltaBB, deltaAB, deltaBA, deltaAA] at h
  linear_combination (norm := noncomm_ring) -h

variable (hτ : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
include hτ hp

/-- The denominator of a modular transformation is invertible. -/
theorem isUnit_det_denominator : IsUnit (deltaBB M - τ * deltaAB M).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_vecMul_eq_zero_iff.2 h0
  have h1 : (deltaBB M - τ * deltaAB M)ᴴ *ᵥ star v = 0 := by
    rw [← star_vecMul, hv0, star_zero]
  have h2 : ∀ Q : Matrix (Fin g) (Fin g) ℂ,
      v ⬝ᵥ (Q * (deltaBB M - τ * deltaAB M)ᴴ) *ᵥ star v = 0 := fun Q => by
    rw [← mulVec_mulVec, h1, mulVec_zero, dotProduct_zero]
  have h3 : ∀ Q : Matrix (Fin g) (Fin g) ℂ,
      v ⬝ᵥ ((deltaBB M - τ * deltaAB M) * Q) *ᵥ star v = 0 := fun Q => by
    rw [← mulVec_mulVec, dotProduct_mulVec, hv0, zero_dotProduct]
  have h4 := hp.map_ofReal.dotProduct_mulVec_pos (x := star v) (star_ne_zero.2 hv)
  have h5 := congrArg (fun A : Matrix (Fin g) (Fin g) ℂ => v ⬝ᵥ A *ᵥ star v)
    ((abelFactor_relation M (τ := τ)).trans (sub_conjTranspose hτ))
  simp only [sub_mulVec, dotProduct_sub, h2, h3, sub_zero, smul_mulVec, dotProduct_smul] at h5
  rw [star_star] at h4
  exact h4.ne' ((smul_eq_zero.1 h5.symm).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))

/-- The period matrix of another basis of cycles is symmetric. -/
theorem isSymm_modularPeriodMatrix : (modularPeriodMatrix τ M).IsSymm := by
  have hu := isUnit_det_denominator M hτ hp
  have hu' : IsUnit (deltaBB M - τ * deltaAB M)ᵀ.det := by rwa [det_transpose]
  have h := period_relation M τ τ
  rw [sub_self, sub_eq_zero] at h
  have e₁ : -(deltaBA M)ᵀ + (deltaAA M)ᵀ * τ = (-deltaBA M + τ * deltaAA M)ᵀ := by
    rw [transpose_add, transpose_neg, transpose_mul, hτ.eq]
  have e₂ : (deltaBB M)ᵀ - (deltaAB M)ᵀ * τ = (deltaBB M - τ * deltaAB M)ᵀ := by
    rw [transpose_sub, transpose_mul, hτ.eq]
  rw [e₁, e₂] at h
  rw [IsSymm, modularPeriodMatrix, abelFactor, transpose_mul, transpose_nonsing_inv]
  rw [← nonsing_inv_mul_cancel_left _ (-deltaBA M + τ * deltaAA M)ᵀ hu, h, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_right _ _ hu']

/-- Its imaginary part is positive definite. -/
theorem posDef_modularPeriodMatrix : ((modularPeriodMatrix τ M).map Complex.im).PosDef := by
  have hs := isSymm_modularPeriodMatrix M hτ hp
  have hu := isUnit_det_denominator M hτ hp
  have hu' : IsUnit (deltaBB M - τ * deltaAB M)ᴴ.det := by
    rw [det_conjTranspose]
    exact hu.star
  have h : ((modularPeriodMatrix τ M).map Complex.im).map Complex.ofReal =
      abelFactor τ M * (τ.map Complex.im).map Complex.ofReal * (abelFactor τ M)ᴴ := by
    refine smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    show (2 * Complex.I) • _ = (2 * Complex.I) • _
    rw [← sub_conjTranspose hs, ← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_conjTranspose hτ,
      ← abelFactor_relation M (τ := τ), modularPeriodMatrix, abelFactor, conjTranspose_mul,
      conjTranspose_nonsing_inv, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ hu', ← Matrix.mul_assoc, nonsing_inv_mul _ hu,
      Matrix.one_mul]
  have h' : (((modularPeriodMatrix τ M).map Complex.im).map Complex.ofReal).PosDef := by
    rw [h]
    refine hp.map_ofReal.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.2 ?_)
    rw [isUnit_iff_isUnit_det, abelFactor, isUnit_nonsing_inv_det_iff]
    exact hu
  refine .of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [hs.apply i j]
  · have h₁ := h'.dotProduct_mulVec_pos (x := fun i => (x i : ℂ))
      fun h₀ => hx (funext fun i => Complex.ofReal_eq_zero.1 (congrFun h₀ i))
    have h₂ : star (fun i => (x i : ℂ)) ⬝ᵥ ((modularPeriodMatrix τ M).map Complex.im).map
        Complex.ofReal *ᵥ (fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (modularPeriodMatrix τ M).map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    rwa [h₂, Complex.zero_lt_real] at h₁

omit hτ hp in
/-- The new cycles in matrix form. -/
theorem changeOfCycles_elim (a b : Fin g → ℂ) :
    (fun i => changeOfCycles M (Sum.elim a b) (Sum.inl i)) =
        (deltaBB M)ᵀ *ᵥ a - (deltaAB M)ᵀ *ᵥ b ∧
      (fun i => changeOfCycles M (Sum.elim a b) (Sum.inr i)) =
        (deltaAA M)ᵀ *ᵥ b - (deltaBA M)ᵀ *ᵥ a := by
  have e : ((M⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) =
      fromBlocks (M.1.toBlocks₂₂)ᵀ (-(M.1.toBlocks₁₂)ᵀ) (-(M.1.toBlocks₂₁)ᵀ) (M.1.toBlocks₁₁)ᵀ := by
    rw [SymplecticGroup.coe_inv, ← fromBlocks_toBlocks M.1, Matrix.J, fromBlocks_transpose,
      fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
    simp
  constructor
  · funext i
    simp [changeOfCycles, e, mulVec, dotProduct, deltaBB, deltaAB, sub_eq_add_neg]
  · funext i
    simp [changeOfCycles, e, mulVec, dotProduct, deltaAA, deltaBA, sub_eq_add_neg, add_comm]

/-- Integrals of a one-form over another basis of cycles. -/
theorem abelFactor_mulVec (a b : Fin g → ℂ) :
    abelFactor τ M *ᵥ (b - τ *ᵥ a) =
      (fun i => changeOfCycles M (Sum.elim a b) (Sum.inr i)) -
        modularPeriodMatrix τ M *ᵥ fun i => changeOfCycles M (Sum.elim a b) (Sum.inl i) := by
  have hu := isUnit_det_denominator M hτ hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := delta_relations M
  rw [(changeOfCycles_elim M a b).1, (changeOfCycles_elim M a b).2]
  have e₁ : (deltaBB M - τ * deltaAB M) * (deltaAA M)ᵀ +
      (-deltaBA M + τ * deltaAA M) * (deltaAB M)ᵀ = 1 := by
    linear_combination (norm := noncomm_ring) h₃ - τ * h₁
  have e₂ : (deltaBB M - τ * deltaAB M) * (deltaBA M)ᵀ +
      (-deltaBA M + τ * deltaAA M) * (deltaBB M)ᵀ = τ := by
    linear_combination (norm := noncomm_ring) h₂ + τ * h₄
  have e₃ : ∀ (A B : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ), abelFactor τ M *ᵥ
      (((deltaBB M - τ * deltaAB M) * A + (-deltaBA M + τ * deltaAA M) * B) *ᵥ v) =
        A *ᵥ v + modularPeriodMatrix τ M *ᵥ (B *ᵥ v) := fun A B v => by
    rw [mulVec_mulVec, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abelFactor,
      nonsing_inv_mul _ hu, Matrix.one_mul, add_mulVec, mulVec_mulVec]
    rfl
  have e₄ := e₃ (deltaAA M)ᵀ (deltaAB M)ᵀ b
  have e₅ := e₃ (deltaBA M)ᵀ (deltaBB M)ᵀ a
  rw [e₁, one_mulVec] at e₄
  rw [e₂] at e₅
  rw [mulVec_sub, e₄, e₅, mulVec_sub]
  abel

end SymplecticGroup

end
