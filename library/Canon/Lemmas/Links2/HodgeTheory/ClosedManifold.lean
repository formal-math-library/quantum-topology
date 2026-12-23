/-
Harmonic forms on a closed manifold are the closed and coclosed ones.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition
import Canon.Published2.HodgeTheory.Codifferential

/-!
# Harmonic forms on a closed manifold

On a closed oriented Riemannian manifold a smooth form whose Laplacian `dδη + δdη` vanishes has
`dη = 0` and `δη = 0`, because `d` and `δ` are adjoint for the inner product of forms.  So the
official harmonic forms `Published2.HodgeTheory.IsHarmonic` are the space `Manifold.harmonicForms`
of the Hodge decomposition.

## Main result

* `Published2.HodgeTheory.isHarmonic_iff_mem_harmonicForms`: the two notions agree.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HodgeTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- The codifferential of a real form is the operator of the Hodge decomposition. -/
theorem codifferential_eq_codiff {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    Published3.codifferential g o η = codiff g o k η := by
  rw [Published3.codifferential, codiff, finrank_euclideanSpace_fin]

variable [NeZero n]

/-- **A closed and coclosed smooth form is harmonic**, on every manifold. -/
theorem isHarmonic_of_mem_harmonicForms {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (h : η ∈ harmonicForms g o k) :
    IsHarmonic g o η := by
  refine ⟨h.1, ?_⟩
  match k with
  | 0 => rw [hodgeLaplacian, h.2.1, codifferential_eq_codiff, codiff_zero]
  | j + 1 =>
    have h0 :
        Manifold.extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ) = 0 := by
      simpa using Manifold.extDeriv_smul (I := 𝓡 n) (k := j) (V := ℝ) 0
        (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ)
    rw [hodgeLaplacian, h.2.1, codifferential_eq_codiff, codifferential_eq_codiff, codiff_zero,
      codiff_eq_zero_of_mem_harmonicForms h, h0, add_zero]

/-- **Hodge's lemma.**  On a closed oriented Riemannian manifold a form is harmonic if and only if
it is smooth, closed and coclosed. -/
theorem isHarmonic_iff_mem_harmonicForms [T2Space M] [CompactSpace M] {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    IsHarmonic g o η ↔ η ∈ harmonicForms g o k := by
  refine ⟨fun h => ?_, isHarmonic_of_mem_harmonicForms g o⟩
  have hs := h.isSmoothForm
  have hΔ := h.hodgeLaplacian_eq_zero
  have zero_right {j : ℕ} {ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ}
      (hζ : IsSmoothForm (𝓡 n) ζ) : formInner g o ζ 0 = 0 := by
    rw [formInner_comm hζ isSmoothForm_zero, formInner_zero_left]
  have closed (h1 : codiff g o k (Manifold.extDeriv (𝓡 n) η) = 0) :
      Manifold.extDeriv (𝓡 n) η = 0 := by
    refine eq_zero_of_formInner_self (g := g) (o := o) hs.extDeriv ?_
    rw [formInner_extDeriv_left hs hs.extDeriv, h1, zero_right hs]
  match k with
  | 0 =>
    rw [hodgeLaplacian, codifferential_eq_codiff] at hΔ
    exact ⟨hs, closed hΔ, eq_zero_of_lt (by omega) _⟩
  | j + 1 =>
    rw [hodgeLaplacian, codifferential_eq_codiff, codifferential_eq_codiff] at hΔ
    have hc : IsSmoothForm (𝓡 n) (codiff g o j η) := hs.codiff
    have h1 : Manifold.extDeriv (𝓡 n) (codiff g o j η) = 0 := by
      refine eq_zero_of_formInner_self (g := g) (o := o) hc.extDeriv ?_
      have h2 := formInner_add_right (g := g) (o := o) hc.extDeriv hc.extDeriv
        (hs.extDeriv.codiff (g := g) (o := o))
      rw [hΔ, formInner_extDeriv_codiff hc hs.extDeriv, add_zero, zero_right hc.extDeriv] at h2
      exact h2.symm
    rw [h1, zero_add] at hΔ
    refine ⟨hs, closed hΔ, extDeriv_hodgeStar_eq_zero ?_⟩
    refine eq_zero_of_formInner_self (g := g) (o := o) hc ?_
    rw [← formInner_extDeriv_left hc hs, h1, formInner_zero_left]

end Published2.HodgeTheory

end
