/-
Matrices of bordisms which are homotopic up to a sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MatrixValues

/-!
# Matrices which are homotopic up to a sign

Numbers of solutions on a bordism are determined up to homotopy and one sign for all of them.

## Main definitions

* `FurtherProofs.InstantonKnot.Entries.boundary r r'`: the matrix `d h + h d` of a map `h`.
* `FurtherProofs.InstantonKnot.Entries.IsHomotopic r r' c c'`: the matrix `c'` is homotopic to `c`
  or to `-c`.

## Main results

* `FurtherProofs.InstantonKnot.Entries.IsHomotopic.exists_isNullHomotopic`: multiples of them.
* `FurtherProofs.InstantonKnot.Entries.IsHomotopic.exists_evaluation_eq`: their values on cycles.
-/

open Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot.Entries

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ} {c c' c'' : Entries N N'}

omit [Fintype κ] [DecidableEq κ] in
theorem differentialRight_smul (a : ℂ) (c : Entries N N') :
    (a • c).differentialRight r = a • c.differentialRight r := by
  funext x y
  simp only [differentialRight, signedSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem differentialLeft_smul (a : ℂ) (c : Entries N N') :
    (a • c).differentialLeft r' = a • c.differentialLeft r' := by
  funext x y
  simp only [differentialLeft, signedSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm]

variable (r r') in
/-- The matrix `d h + h d` of a map `h`. -/
def boundary : Entries N N' →ₗ[ℂ] Entries N N' where
  toFun h := h.differentialRight r + h.differentialLeft r'
  map_add' h h' := by
    funext x y
    simp only [differentialRight, differentialLeft, signedSum, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a h := by rw [differentialRight_smul, differentialLeft_smul, smul_add, RingHom.id_apply]

theorem isNullHomotopic_of_mem (h : c ∈ LinearMap.range (boundary r r')) :
    c.IsNullHomotopic r r' := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h, fun _ _ => 1, fun _ _ => 1, fun x y =>
    (congrArg₂ (· + ·) (one_mul (h.differentialRight r x y)) (one_mul _)).symm⟩

variable (r r' c c') in
/-- The matrix `c'` is homotopic to `c` or to `-c`. -/
def IsHomotopic : Prop := ∃ e : ℤˣ, c' - e • c ∈ LinearMap.range (boundary r r')

namespace IsHomotopic

theorem trans (h : IsHomotopic r r' c c') (h' : IsHomotopic r r' c' c'') :
    IsHomotopic r r' c c'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e' * e, ?_⟩
  have h1 := add_mem he' (zsmul_mem he e')
  rwa [← Units.smul_def, smul_sub, smul_smul, sub_add_sub_cancel] at h1

/-- The difference of homotopic matrices, up to a sign. -/
theorem exists_isNullHomotopic_sub (h : IsHomotopic r r' c c') :
    ∃ e : ℤˣ, IsNullHomotopic r r' (c' - ((e : ℤ) : ℂ) • c) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, isNullHomotopic_of_mem ?_⟩
  rwa [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ] at he

/-- Multiples of homotopic matrices are homotopic up to a factor. -/
theorem exists_isNullHomotopic (h : IsHomotopic r r' c c') {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ IsNullHomotopic r r' (a' • c' - b • a • c) := by
  obtain ⟨e, he⟩ := h
  refine ⟨a' * e / a, div_ne_zero (mul_ne_zero ha' (Int.cast_ne_zero.2 e.ne_zero)) ha, ?_⟩
  have h1 := Submodule.smul_mem _ a' he
  rw [smul_sub, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul] at h1
  rw [smul_smul, div_mul_cancel₀ _ ha]
  exact isNullHomotopic_of_mem h1

/-- **Homotopic matrices have the same values** on cycles and cocycles, up to one sign. -/
theorem exists_evaluation_eq (h : IsHomotopic r r' c c') (D : Numbers) : ∃ e : ℤˣ,
    ∀ (a : ∀ i, (N i).Generator → ℂ) (φ : ∀ k, (N' k).Generator → ℂ),
      (∀ i, a i ᵥ* (N i).differential = 0) → (∀ k, φ k ᵥ* (N' k).differentialᵀ = 0) →
        evaluation c' a φ = e * evaluation c a φ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun a φ ha hφ => ?_⟩
  rw [← evaluation_mul, ← sub_eq_zero, ← evaluation_sub,
    ← D.evaluation_eq_zero (isNullHomotopic_of_mem he) ha hφ]
  congr
  funext x y
  simp [Units.smul_def]

end IsHomotopic

end FurtherProofs.InstantonKnot.Entries
