import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral gaps and quadratic forms

Let `E₀` be an eigenvalue of a bounded self-adjoint operator `H` on a complex Hilbert space. The
rest of the spectrum lies above `E₀ + Δ` exactly if the quadratic form of `H` is at least `E₀ + Δ`
on the unit vectors orthogonal to the eigenspace. The second direction is proved for a simple
eigenvalue.

## Main results

* `Published.Quantum.le_inner_of_gap`: a spectral gap bounds the quadratic form from below.
* `Published.Quantum.gap_of_le_inner`: the bound of the quadratic form gives the gap.
-/

namespace Published.Quantum

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If the spectrum of a self-adjoint operator lies in `{E₀} ∪ [E₀ + Δ, ∞)`, then its quadratic form
is at least `E₀ + Δ` on the unit vectors that are orthogonal to the eigenspace of `E₀`. -/
theorem le_inner_of_gap {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hs : spectrum ℝ H ⊆ {E₀} ∪ Set.Ici (E₀ + Δ)) {φ : E}
    (hφ : φ ∈ (Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ))ᗮ) :
    (E₀ + Δ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re := by
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℂ] E, A = H - algebraMap ℝ _ E₀ := ⟨_, rfl⟩
  have hAs : IsSelfAdjoint A := hA ▸ hH.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all E₀))
  have hsmul : ∀ (c : ℝ) (x : E), algebraMap ℝ (E →L[ℂ] E) c x = (c : ℂ) • x := fun c x => by
    simp [Algebra.algebraMap_eq_smul_one]
  have hAx : ∀ x, A x = H x - (E₀ : ℂ) • x := fun x => by rw [hA, sub_apply, hsmul]
  have h1 : 0 ≤ cfc (fun x : ℝ => (x - E₀) * (x - E₀ - Δ) * (x - E₀)) H := by
    refine cfc_nonneg fun x hx => ?_
    rcases hs hx with rfl | hx
    · simp
    · have : E₀ + Δ ≤ x := hx
      have h2 : 0 ≤ x - E₀ - Δ := by linarith
      have h3 : 0 ≤ x - E₀ := by linarith
      positivity
  have h2 : cfc (fun x : ℝ => x - E₀) H = A := by
    rw [cfc_sub _ _ H, cfc_id' ℝ H, cfc_const _ H, hA]
  rw [cfc_mul _ _ H, cfc_mul _ _ H, cfc_sub (fun x : ℝ => x - E₀) _ H, h2, cfc_const _ H,
    ContinuousLinearMap.nonneg_iff_isPositive] at h1
  have hsym : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y => hAs.isSymmetric x y
  -- the inequality holds on the range of `A`
  have h3 : ∀ u, Δ * ‖A u‖ ^ 2 ≤ (⟪A u, A (A u)⟫_ℂ).re := fun u => by
    have h4 := h1.re_inner_nonneg_right u
    change 0 ≤ (⟪u, A ((A - algebraMap ℝ _ Δ) (A u))⟫_ℂ).re at h4
    rw [← hsym, sub_apply, inner_sub_right, hsmul, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h4
    exact sub_nonneg.mp h4
  have h5 : φ ∈ closure (Set.range A) := by
    have h6 : A.ker = Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) := by
      ext x
      rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
      exact (hAx x ▸ sub_eq_zero :)
    rw [← h6, ContinuousLinearMap.orthogonal_ker, hAs.adjoint_eq] at hφ
    exact hφ
  have h6 : Δ * ‖φ‖ ^ 2 ≤ (⟪φ, A φ⟫_ℂ).re := by
    refine closure_minimal (s := Set.range A) (t := {ψ | Δ * ‖ψ‖ ^ 2 ≤ (⟪ψ, A ψ⟫_ℂ).re}) ?_ ?_ h5
    · rintro _ ⟨u, rfl⟩
      exact h3 u
    · exact isClosed_le (by fun_prop) (by fun_prop)
  rw [hAx, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h6
  rw [← RCLike.re_eq_complex_re]
  linarith

/-- If `Ψ` is an eigenvector for `E₀` and the quadratic form is at least `E₀ + Δ` on the unit vectors
orthogonal to `Ψ`, then `E₀` is a simple eigenvalue and the spectrum lies in
`{E₀} ∪ [E₀ + Δ, ∞)`. -/
theorem gap_of_le_inner {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {Ψ : E} (hΨ : ‖Ψ‖ = 1) {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hE : H Ψ = (E₀ : ℂ) • Ψ)
    (h : ∀ φ, ⟪Ψ, φ⟫_ℂ = 0 → (E₀ + Δ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re) :
    Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) = ℂ ∙ Ψ ∧
      spectrum ℝ H ⊆ {E₀} ∪ Set.Ici (E₀ + Δ) := by
  have hsym : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ := fun x y => hH.isSymmetric x y
  -- a vector is the sum of a multiple of `Ψ` and a vector orthogonal to it
  have hdec : ∀ x, ⟪Ψ, x - ⟪Ψ, x⟫_ℂ • Ψ⟫_ℂ = 0 := fun x => by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ]
    simp
  constructor
  · ext x
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨⟪Ψ, x⟫_ℂ, ?_⟩
      have h1 := h _ (hdec x)
      have hx' : H x = (E₀ : ℂ) • x := hx
      have h2 : H (x - ⟪Ψ, x⟫_ℂ • Ψ) = (E₀ : ℂ) • (x - ⟪Ψ, x⟫_ℂ • Ψ) := by
        rw [map_sub, map_smul, hx', hE, smul_sub, smul_comm]
      rw [h2, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq] at h1
      have h3 : ‖x - ⟪Ψ, x⟫_ℂ • Ψ‖ ^ 2 ≤ 0 := by nlinarith
      have h4 : x - ⟪Ψ, x⟫_ℂ • Ψ = 0 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h3 (sq_nonneg _))
        exact norm_eq_zero.mp this
      exact (sub_eq_zero.mp h4).symm
    · rintro ⟨c, rfl⟩
      change H (c • Ψ) = _
      rw [map_smul, hE, smul_comm]
  · intro x hx
    by_contra hne
    obtain ⟨h1, h2⟩ : x ≠ E₀ ∧ x < E₀ + Δ := by
      simpa [not_or] using hne
    refine hx ?_
    obtain ⟨A, hA⟩ : ∃ A : E →L[ℂ] E, A = H - algebraMap ℝ _ x := ⟨_, rfl⟩
    have hAs : IsSelfAdjoint A := hA ▸ hH.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all x))
    have hAx : ∀ y, A y = H y - (x : ℂ) • y := fun y => by
      rw [hA, sub_apply, Algebra.algebraMap_eq_smul_one]
      simp
    have hsymA : ∀ y z, ⟪A y, z⟫_ℂ = ⟪y, A z⟫_ℂ := fun y z => hAs.isSymmetric y z
    obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ |E₀ - x| ∧ c ≤ E₀ + Δ - x :=
      ⟨min |E₀ - x| (E₀ + Δ - x), lt_min (abs_pos.mpr (sub_ne_zero.mpr h1.symm)) (by linarith),
        min_le_left _ _, min_le_right _ _⟩
    have h3 : ∀ φ, ⟪Ψ, φ⟫_ℂ = 0 → c * ‖φ‖ ≤ ‖A φ‖ := fun φ hφ => by
      have h4 := h φ hφ
      have h5 : (⟪φ, A φ⟫_ℂ).re = (⟪φ, H φ⟫_ℂ).re - x * ‖φ‖ ^ 2 := by
        rw [hAx, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
          ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      have h6 : (⟪φ, A φ⟫_ℂ).re ≤ ‖φ‖ * ‖A φ‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      rcases (norm_nonneg φ).eq_or_lt with h7 | h7
      · rw [← h7, mul_zero]
        exact norm_nonneg _
      · refine le_of_mul_le_mul_left ?_ h7
        nlinarith [sq_nonneg ‖φ‖]
    have h4 : ∀ y, c ^ 2 * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2 := fun y => by
      obtain ⟨φ, a, hφ, rfl⟩ : ∃ (φ : E) (a : ℂ), ⟪Ψ, φ⟫_ℂ = 0 ∧ y = a • Ψ + φ :=
        ⟨y - ⟪Ψ, y⟫_ℂ • Ψ, ⟪Ψ, y⟫_ℂ, hdec y, by abel⟩
      have h5 : A Ψ = ((E₀ - x : ℝ) : ℂ) • Ψ := by
        rw [hAx, hE, Complex.ofReal_sub, sub_smul]
      have h6 : ⟪a • Ψ, φ⟫_ℂ = 0 := by rw [inner_smul_left, hφ, mul_zero]
      have h7 : ⟪A (a • Ψ), A φ⟫_ℂ = 0 := by
        rw [map_smul, h5, inner_smul_left, inner_smul_left, ← hsymA, h5, inner_smul_left, hφ]
        simp
      have h8 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h6
      have h9 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h7
      have h10 : ‖A (a • Ψ)‖ = ‖a • Ψ‖ * |E₀ - x| := by
        rw [map_smul, h5, norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        ring
      have h11 := h3 φ hφ
      have h12 : c * ‖a • Ψ‖ ≤ ‖A (a • Ψ)‖ := by
        rw [h10, mul_comm]
        exact mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      rw [map_add, sq ‖_ + _‖, sq ‖_ + _‖, h8, h9]
      nlinarith [norm_nonneg φ, norm_nonneg (a • Ψ), mul_self_le_mul_self (by positivity) h11,
        mul_self_le_mul_self (by positivity) h12]
    have h5 : IsUnit (A * A) := by
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨c ^ 2, sq_nonneg c⟩)
        (pow_pos hc 2) fun y => ?_
      have h6 : ⟪(A * A) y, y⟫_ℂ = ((‖A y‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪A (A y), y⟫_ℂ = _
        rw [hsymA, inner_self_eq_norm_sq_to_K]
        simp
      rw [h6, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact h4 y
    have h6 : algebraMap ℝ (E →L[ℂ] E) x - H = -A := by rw [hA, neg_sub]
    change IsUnit (algebraMap ℝ (E →L[ℂ] E) x - H)
    rw [h6]
    exact ((Commute.refl A).isUnit_mul_iff.mp h5).1.neg

end Published.Quantum
