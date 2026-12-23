/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomClass.ConjugateClass
import Canon.Lemmas.KTheory.ThomClass.ThomSquare
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Spinors of the complexification of a representation

The spinors of the complexification of a real representation `V` are its exterior algebra.  They are
the spinors of `V × V` with a vacuum, an even vector that the group fixes and that the annihilation
operators kill.  So their Thom class depends on the representation and its form alone.  The spinors
of `V` times the conjugate spinors are of this kind.

## Main definitions

* `KTheory.SpinorModule.IsComplexification`: the exterior algebra of the complexification.

## Main results

* `KTheory.SpinorModule.isComplexification_prod_conj`: spinors times the conjugate spinors.
* `KTheory.SpinorModule.IsComplexification.thomClass_eq`: the Thom class is unique.
-/

noncomputable section

open Matrix Topology
open scoped Kronecker

namespace KTheory

open CompactOperatorBundle

namespace SpinorModule

variable {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction K V]

/-- A module of spinors of `V × V` is the **exterior algebra of the complexification** of `V`, where
`(v, w)` stands for `v + i w`, if it has a vacuum: an even vector `ω ≠ 0` that the group fixes, with
`c(v) ω = i c(i v) ω` for all `v`. -/
def IsComplexification {Q : V × V → ℝ} (T : SpinorModule K (V × V) Q) : Prop :=
  ∃ ω : Fin (2 ^ T.m) → ℂ, ω ≠ 0 ∧ T.evenProj *ᵥ ω = ω ∧ (∀ k, T.rep k *ᵥ ω = ω) ∧
    ∀ v, T.clifford (v, 0) *ᵥ ω = Complex.I • T.clifford (0, v) *ᵥ ω

/-- **Spinors times the conjugate spinors** are the exterior algebra of the complexification. -/
theorem isComplexification_prod_conj {q : V → ℝ} (S : SpinorModule K V q) :
    (S.prod S.conj).IsComplexification := by
  let e := pairIndex S.m S.m
  let X : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ := 1 - Complex.I • S.gradingMatrix
  have he (M N : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) :
      (M ⊗ₖ N).submatrix e.symm e.symm *ᵥ (vec X ∘ e.symm) = vec (N * X * Mᵀ) ∘ e.symm := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
      Function.comp_id, kronecker_mulVec_vec]
  have hγ : S.gradingMatrixᵀ = S.gradingMatrix := diagonal_transpose _
  refine ⟨vec X ∘ e.symm, fun h => ?_, funext fun k => ?_, fun k => ?_, fun v => ?_⟩
  · let i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
    have h₁ : X i i = 0 :=
      (congrArg (vec X) (e.symm_apply_apply (i, i))).symm.trans (congrFun h (e (i, i)))
    have h₂ := congrArg Complex.re h₁
    by_cases h₃ : S.even i <;> simp [X, gradingMatrix, h₃] at h₂
  · obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    refine (mulVec_diagonal _ _ _).trans ?_
    have h₁ : (vec X ∘ e.symm) (e (i, j)) = X j i := congrArg (vec X) (e.symm_apply_apply (i, j))
    by_cases h : (S.prod S.conj).even (e (i, j)) = true
    · exact (congrArg (· * _) (if_pos h)).trans (one_mul _)
    · have hij : j ≠ i := fun hij =>
        h ((S.prod_even S.conj (i, j)).trans (hij ▸ beq_self_eq_true (S.even j)))
      refine (congrArg (· * _) (if_neg h)).trans ((zero_mul _).trans (h₁.trans ?_).symm)
      simp [X, gradingMatrix, hij]
  · refine (he (S.rep k) (conjRep S.rep k)).trans (congrArg (vec · ∘ e.symm) ?_)
    have h₁ : conjRep S.rep k * S.gradingMatrix = S.gradingMatrix * conjRep S.rep k :=
      S.conj.rep_gradingMatrix k
    have h₂ : conjRep S.rep k * (S.rep k)ᵀ = 1 := by
      refine (transpose_mul (S.rep k) (star (S.rep k))).symm.trans ?_
      rw [mem_unitaryGroup_iff.1 (S.rep_mem_unitary k), transpose_one]
    rw [mul_sub, mul_one, mul_smul_comm, h₁, ← smul_mul_assoc, ← one_sub_mul, mul_assoc, h₂,
      mul_one]
  · have h₁ : S.sumClifford S.conj (v, 0) = S.clifford v ⊗ₖ
        (1 : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) := by
      rw [sumClifford, map_zero, kronecker_zero, add_zero]
      rfl
    have h₂ : S.sumClifford S.conj (0, v) = S.gradingMatrix ⊗ₖ (S.clifford v)ᵀ := by
      rw [sumClifford, map_zero, zero_kronecker, zero_add, ← S.clifford_conjTranspose v]
      rfl
    have h₃ : (S.clifford v)ᵀ * S.gradingMatrix = -(S.gradingMatrix * (S.clifford v)ᵀ) := by
      have h := congrArg transpose (S.gradingMatrix_clifford v)
      rwa [transpose_mul, transpose_neg, transpose_mul, hγ] at h
    have h₄ : X * (S.clifford v)ᵀ = Complex.I • ((S.clifford v)ᵀ * X * S.gradingMatrixᵀ) := by
      rw [hγ, sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, sub_mul, mul_smul_comm,
        smul_mul_assoc, mul_assoc, S.gradingMatrix_mul_self, mul_one, smul_sub, smul_smul,
        Complex.I_mul_I, h₃]
      module
    refine ((congrArg (submatrix · _ _ *ᵥ _) h₁).trans ((he _ _).trans ?_)).trans
      (congrArg (Complex.I • ·) ((congrArg (submatrix · _ _ *ᵥ _) h₂).trans (he _ _))).symm
    exact congrArg (vec · ∘ e.symm) ((congrArg (· * _) (one_mul X)).trans h₄)

section unique

variable {q : V → ℝ} (T : SpinorModule K (V × V) fun v => q v.1 + q v.2)

/-- **The vacuum is unique** up to a factor. -/
theorem exists_eq_smul_of_vacuum {ω ω' : Fin (2 ^ T.m) → ℂ} (h₀ : ω ≠ 0)
    (h : ∀ v, T.clifford (v, 0) *ᵥ ω = Complex.I • T.clifford (0, v) *ᵥ ω)
    (h' : ∀ v, T.clifford (v, 0) *ᵥ ω' = Complex.I • T.clifford (0, v) *ᵥ ω') :
    ∃ r : ℂ, ω' = r • ω := by
  obtain ⟨P, hP⟩ : ∃ P, Module.finrank ℝ V = P := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := T.exists_coordinates_fst hP
  have hm : T.m = 0 + P := by
    have := T.finiteDimensional
    have : FiniteDimensional ℝ V := .of_injective (LinearMap.inl ℝ V V) LinearMap.inl_injective
    have h₁ := T.finrank_eq
    rw [Module.finrank_prod, hP] at h₁
    omega
  obtain ⟨W, σ, h₁, h₂, hc, -⟩ := FurtherNotions.exists_unitary_spinorModule_gamma T hm
    ((Spinors.complexify e.toLinearEquiv).trans (Spinors.complexCoords P)) fun v => by
      rw [LinearEquiv.trans_apply, Spinors.complexCoords_dotProduct, Spinors.linesNorm_complexify]
      exact congrArg₂ (· + ·) (he v.1) (he v.2)
  have hW (v : V × V) : Spinors.unitaryClifford P (Spinors.complexify e.toLinearEquiv v) * Wᴴ =
      Wᴴ * T.clifford v := by
    rw [← Spinors.complexGamma_complexCoords]
    refine Eq.trans ?_ (congrArg (Wᴴ * · * Wᴴ) (hc v).symm |>.trans ?_)
    · rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
      rfl
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, h₂, Matrix.mul_one]
  have key {x : Fin (2 ^ T.m) → ℂ}
      (hx : ∀ v, T.clifford (v, 0) *ᵥ x = Complex.I • T.clifford (0, v) *ᵥ x) :
      ∃ r : ℂ, x = r • W *ᵥ Spinors.vacuum P := by
    obtain ⟨r, hr⟩ := Spinors.exists_eq_smul_vacuum (x := Wᴴ *ᵥ x) fun z => by
      obtain ⟨v, rfl⟩ := (Spinors.complexify e.toLinearEquiv).surjective z
      have hI : Complex.I • Spinors.complexify e.toLinearEquiv v =
          Spinors.complexify e.toLinearEquiv (-v.2, v.1) := funext fun j => by
        apply Complex.ext <;> simp [Spinors.complexify]
      have hv₁ : T.clifford v = T.clifford (v.1, 0) + T.clifford (0, v.2) := by
        rw [← map_add]
        simp
      have hv₂ : T.clifford (-v.2, v.1) = T.clifford (0, v.1) - T.clifford (v.2, 0) := by
        rw [← map_sub]
        simp
      rw [mulVec_mulVec, Spinors.annihilation, hI, Matrix.sub_mul, Matrix.smul_mul, hW, hW,
        ← Matrix.mul_smul, ← Matrix.mul_sub, ← mulVec_mulVec, hv₁, hv₂, sub_mulVec, smul_mulVec,
        add_mulVec, sub_mulVec, hx, hx, smul_sub, smul_smul, Complex.I_mul_I]
      simp
    refine ⟨r, ?_⟩
    rw [← mulVec_smul, ← hr, mulVec_mulVec, h₂, one_mulVec]
  obtain ⟨r, hr⟩ := key h
  obtain ⟨r', hr'⟩ := key h'
  have hr₀ : r ≠ 0 := fun h => h₀ (by rw [hr, h, zero_smul])
  exact ⟨r' / r, by rw [hr, hr', smul_smul, div_mul_cancel₀ _ hr₀]⟩

variable {T} [ContinuousSMul K V]

/-- **The Thom class of the complexification** does not depend on the spinors. -/
theorem IsComplexification.thomClass_eq {T' : SpinorModule K (V × V) fun v => q v.1 + q v.2}
    (h : T.IsComplexification) (h' : T'.IsComplexification) : T.thomClass = T'.thomClass := by
  obtain ⟨ω, h₀, he, hr, hc⟩ := h
  obtain ⟨ω', h₀', he', hr', hc'⟩ := h'
  obtain ⟨U, σ, χ, h₁, h₂, -, hcl, hE, hrep⟩ := FurtherNotions.exists_unitary_of_spinorModules T T'
  have hU : U *ᵥ ω ≠ 0 := fun h =>
    h₀ (by rw [← one_mulVec ω, ← h₁, ← mulVec_mulVec, h, mulVec_zero])
  obtain ⟨r, hω⟩ := T'.exists_eq_smul_of_vacuum (ω' := U *ᵥ ω) h₀' hc' fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, hcl, hcl, ← mulVec_mulVec, ← mulVec_mulVec, hc, mulVec_smul]
  have hχ (k : K) : (χ k : ℂ) = 1 := by
    have h := congrArg (· *ᵥ ω) (hrep k)
    simp only [smul_mulVec, ← mulVec_mulVec, hr] at h
    rw [hω, mulVec_smul, hr', ← hω] at h
    exact smul_left_injective ℂ hU (h.symm.trans (one_smul ℂ _).symm)
  have hone (S : SpinorModule K (V × V) fun v => q v.1 + q v.2) {x : Fin (2 ^ S.m) → ℂ}
      (hx : S.evenProj *ᵥ x = x) : (S.evenProj - S.oddProj) *ᵥ x = x := by
    rw [← sub_eq_of_eq_add' S.oddProj_mul_self.2.2.2.2.symm, sub_mulVec, sub_mulVec, hx, one_mulVec,
      sub_self, sub_zero]
  have hσ : ((σ : ℤ) : ℂ) = 1 := by
    have h := congrArg (· *ᵥ ω) hE
    simp only [smul_mulVec, ← mulVec_mulVec, hone T he] at h
    rw [hω, mulVec_smul, hone T' he', ← hω] at h
    exact smul_left_injective ℂ hU (h.symm.trans (one_smul ℂ _).symm)
  rw [T.thomClass_eq_twistClass T' (ν := 1) continuous_const h₁ h₂ hcl (by rw [hE, hσ, one_smul])
    fun k => ?_, twistClass_one _ fun _ => rfl]
  rw [hrep, hχ, one_smul, MonoidHom.one_apply, one_smul]

end unique

end SpinorModule

end KTheory
