/-
The relations of a quantum matrix in the form of Faddeev, Reshetikhin and Takhtajan.
-/
import Canon.Lemmas.Hopf.FRT.Basic
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Published2.QuantumMatrix.Basic
import Canon.QuantumGroup.GlRMatrix
import Mathlib.Tactic.LinearCombination

/-!
# Quantum matrices and the R-matrix of `gl_n`

The relations of a quantum matrix for the unit `q` are the entries of `R T₁ T₂ = T₂ T₁ R` for the
R-matrix `R` of `gl_n` at the parameter `q⁻¹`.

## Main results

* `Published2.QuantumMatrix.isQuantumMatrix_iff_isQMatrix`: quantum matrices are those of the
  lemmas on `O_q(SL_n)`.
* `Published2.QuantumMatrix.isRTT_iff_isQuantumMatrix`: they are the solutions of
  `R T₁ T₂ = T₂ T₁ R`.
-/

namespace Published2.QuantumMatrix

open QuantumGroup Bialgebra.FRT

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- The two sides of an entry of `R T₁ T₂ = T₂ T₁ R` for the R-matrix of `gl_n`. -/
theorem sum_glRMatrix_smul (q : Rˣ) (X : Matrix (Fin n) (Fin n) B) (i j k l : Fin n) :
    (∑ a, ∑ b, glRMatrix q n (i, j) (a, b) • (X a k * X b l) =
      (if i = j then (q : R) else 1) • (X i k * X j l) +
        (if j < i then (q : R) - ↑q⁻¹ else 0) • (X j k * X i l)) ∧
    (∑ a, ∑ b, glRMatrix q n (a, b) (k, l) • (X j b * X i a) =
      (if k = l then (q : R) else 1) • (X j l * X i k) +
        (if k < l then (q : R) - ↑q⁻¹ else 0) • (X j k * X i l)) := by
  have h1 : ∀ a b : Fin n, glRMatrix q n (i, j) (a, b) =
      (if a = i then if b = j then if i = j then (q : R) else 1 else 0 else 0) +
        if a = j then if b = i then if j < i then (q : R) - ↑q⁻¹ else 0 else 0 else 0 := by
    intro a b
    simp only [glRMatrix, Matrix.of_apply, Prod.mk.injEq, ← ite_and]
    congr 1
    exact if_congr ⟨fun h => ⟨h.2.1.symm, h.2.2, h.2.1 ▸ h.1⟩, fun h => ⟨h.1 ▸ h.2.2, h.1.symm, h.2.1⟩⟩
      rfl rfl
  have h2 : ∀ a b : Fin n, glRMatrix q n (a, b) (k, l) =
      (if a = k then if b = l then if k = l then (q : R) else 1 else 0 else 0) +
        if a = l then if b = k then if k < l then (q : R) - ↑q⁻¹ else 0 else 0 else 0 := by
    intro a b
    simp only [glRMatrix, Matrix.of_apply, Prod.mk.injEq]
    congr 1
    · by_cases ha : k = a <;> by_cases hb : l = b <;> simp [ha, hb, eq_comm]
    · rcases eq_or_ne a l with rfl | ha <;> rcases eq_or_ne b k with rfl | hb <;>
        simp [*, Ne.symm]
  constructor
  · simp [h1, add_smul, Finset.sum_add_distrib]
  · simp [h2, add_smul, Finset.sum_add_distrib]

/-- The relations of a quantum matrix in the form that the lemmas on `O_q(SL_n)` use. -/
theorem isQuantumMatrix_iff_isQMatrix {X : Matrix (Fin n) (Fin n) B} :
    IsQuantumMatrix q X ↔ IsQMatrix q fun i j => X i j := by
  constructor
  · intro h
    refine ⟨fun i k l => h.row i, fun i j k => h.column k, fun i j k l => h.antidiagonal,
      fun i j k l hij hkl => ?_⟩
    linear_combination (norm := module) -h.diagonal hij hkl
  · intro h
    refine ⟨h.row, fun k hij => h.col hij k, h.anti, fun hij hkl => ?_⟩
    rw [h.diag hij hkl]
    module

/-- A matrix satisfies `R T₁ T₂ = T₂ T₁ R` for the R-matrix of `gl_n` at `q⁻¹` exactly when it is a
quantum matrix for `q`. -/
theorem isRTT_iff_isQuantumMatrix {X : Matrix (Fin n) (Fin n) B} :
    IsRTT (glRMatrix q⁻¹ n) X ↔ IsQuantumMatrix q X := by
  rw [isQuantumMatrix_iff_isQMatrix]
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  simp only [IsRTT, (sum_glRMatrix_smul q⁻¹ X _ _ _ _).1, (sum_glRMatrix_smul q⁻¹ X _ _ _ _).2,
    inv_inv]
  constructor
  · intro h
    have hanti : ∀ {i j k l : Fin n}, i < j → k < l → X i l * X j k = X j k * X i l := by
      intro i j k l hij hkl
      have h' := h i j l k
      simpa only [hij.ne, hij.not_gt, hkl.ne', hkl.not_gt, if_false, zero_smul, add_zero,
        one_smul] using h'
    refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l => hanti,
      fun i j k l hij hkl => ?_⟩
    · have h' := h i i l k
      simp only [hkl.ne', hkl.not_gt, if_true, if_false, lt_irrefl, zero_smul, add_zero,
        one_smul] at h'
      rw [← h', smul_smul, hq, one_smul]
    · have h' := h j i k k
      simp only [hij.ne', hij, if_true, if_false, lt_irrefl, zero_smul, add_zero, one_smul] at h'
      linear_combination (norm := module) h'
    · have h' := h i j k l
      simp only [hij.ne, hij.not_gt, hkl.ne, hkl, if_true, if_false, zero_smul, add_zero,
        one_smul] at h'
      rw [h', hanti hij hkl]
  · intro h i j k l
    rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [hij.ne, hij.not_gt, hkl.ne, hkl, if_true, if_false, zero_smul, add_zero, one_smul]
      rw [h.diag hij hkl, h.anti hij hkl]
    · simp only [hij.ne, hij.not_gt, lt_irrefl, if_true, if_false, zero_smul, add_zero, one_smul]
      rw [h.col hij k, smul_smul, Units.inv_mul, one_smul]
    · simp only [hij.ne, hij.not_gt, hkl.ne', hkl.not_gt, if_false, zero_smul, add_zero, one_smul]
      exact h.anti hij hkl
    · simp only [hkl.ne, hkl, lt_irrefl, if_true, if_false, zero_smul, add_zero, one_smul]
      rw [h.row i hkl]
      module
    · simp
    · simp only [hkl.ne', hkl.not_gt, lt_irrefl, if_true, if_false, zero_smul, add_zero, one_smul]
      rw [h.row i hkl, smul_smul, Units.inv_mul, one_smul]
    · simp only [hij.ne', hij, hkl.ne, hkl, if_true, if_false, one_smul]
      rw [h.anti hij hkl]
    · simp only [hij.ne', hij, lt_irrefl, if_true, if_false, zero_smul, add_zero, one_smul]
      rw [h.col hij k]
      module
    · simp only [hij.ne', hij, hkl.ne', hkl.not_gt, if_true, if_false, zero_smul, add_zero,
        one_smul]
      rw [h.diag hij hkl]

end Published2.QuantumMatrix
