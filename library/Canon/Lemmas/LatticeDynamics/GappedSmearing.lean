/-
Averaged evolutions under a gapped Hamiltonian.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Averaging over the evolution preserves a gapped spectral subspace

If the Fourier integral of an integrable weight vanishes at frequencies of modulus at least `γ` and
a projection commuting with a Hamiltonian separates its spectrum by at least `γ`, then every
averaged evolution commutes with that projection, and the average of the Hamiltonian is the
Hamiltonian when the weight has integral one.

* `LatticeDynamics.commute_smearedEvolution_of_gap`: the average commutes with the projection.
* `LatticeDynamics.smearedEvolution_self`: the average of the Hamiltonian.
-/

open MeasureTheory Module
open scoped InnerProductSpace

namespace LatticeDynamics

/-- The averaged evolution of the Hamiltonian is the Hamiltonian times the integral of the
weight. -/
theorem smearedEvolution_self {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) (H : A) :
    smearedEvolution W H H = (∫ t, W t) • H := by
  have h : ∀ t, heisenberg H t H = H := fun t => by
    have hc : Commute H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) :=
      ((Commute.refl H).smul_right _).exp_right
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [heisenberg, ← hc.eq, mul_assoc, ← NormedSpace.exp_add_of_commute
      ((Commute.refl _).neg_right), add_neg_cancel, NormedSpace.exp_zero, mul_one]
  simp only [smearedEvolution, h]
  exact integral_smul_const W H

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The exponential of an operator acts on an eigenvector by the exponential of the eigenvalue. -/
theorem exp_apply_eigenvector {K : E →L[ℂ] E} {ψ : E} {z : ℂ} (hψ : K ψ = z • ψ) :
    NormedSpace.exp K ψ = Complex.exp z • ψ := by
  have hpow : ∀ n : ℕ, (K ^ n) ψ = z ^ n • ψ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul, hψ, smul_smul, pow_succ]
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ) K).hasSum
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝔸 := E →L[ℂ] E) ℂ) K] at h
  have h1 := h.mapL (ContinuousLinearMap.apply ℂ E ψ)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow,
    smul_smul] at h1
  refine h1.unique ?_
  have h2 := (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).hasSum
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝔸 := ℂ) ℂ) z, ← Complex.exp_eq_exp_ℂ] at h2
  simpa using h2.smul_const ψ

variable [CompleteSpace E]

/-- The matrix coefficient of an averaged evolution between two eigenvectors. -/
theorem inner_smearedEvolution_eigenvector {W : ℝ → ℝ} (hW : Integrable W) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) {φ ψ : E} {a b : ℝ} (hφ : H φ = (a : ℂ) • φ) (hψ : H ψ = (b : ℂ) • ψ)
    (B : E →L[ℂ] E) :
    ⟪φ, smearedEvolution W H B ψ⟫_ℂ
      = (∫ t, (W t : ℂ) * Complex.exp (((a - b) * t : ℝ) * Complex.I)) * ⟪φ, B ψ⟫_ℂ := by
  have hint := integrable_heisenberg hW hH B
  rw [smearedEvolution, ContinuousLinearMap.integral_apply hint,
    ← innerSL_apply_apply ℂ φ (∫ t, (W t • heisenberg H t B) ψ),
    ← (innerSL ℂ φ).integral_comp_comm (hint.apply_continuousLinearMap ψ), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH)
  simp only [innerSL_apply_apply, smul_apply, heisenberg, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [exp_apply_eigenvector (K := -((Complex.I * (t : ℂ)) • H)) (z := -(Complex.I * t * b))
      (by simp only [neg_apply, smul_apply, hψ, smul_smul, neg_smul]),
    map_smul, map_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right]
  have hadj : ⟪φ, NormedSpace.exp ((Complex.I * (t : ℂ)) • H) (B ψ)⟫_ℂ
      = Complex.exp (Complex.I * t * a) * ⟪φ, B ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      NormedSpace.star_exp, star_smul, hH.star_eq,
      exp_apply_eigenvector (z := -(Complex.I * t * a))
        (by simp [hφ, smul_smul, -Complex.coe_smul]),
      inner_smul_left, ← Complex.exp_conj]
    simp
  rw [hadj, show ((((a - b) * t : ℝ) : ℂ) * Complex.I)
      = Complex.I * t * a + -(Complex.I * t * b) by push_cast; ring, Complex.exp_add]
  ring

/-- Averaged evolutions under a Hamiltonian commute with a projection that separates its spectrum
by a gap outside which the Fourier integral of the weight vanishes. -/
theorem commute_smearedEvolution_of_gap {W : ℝ → ℝ} (hW : Integrable W) {γ : ℝ}
    (hfourier : ∀ c : ℝ, γ ≤ |c| → ∫ t, (W t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0)
    {H P : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hP : IsStarProjection P) (hHP : Commute H P)
    (hgap : ∀ (a b : ℝ) (φ ψ : E), φ ≠ 0 → ψ ≠ 0 → H φ = (a : ℂ) • φ → H ψ = (b : ℂ) • ψ →
      P φ = 0 → P ψ = ψ → γ ≤ |a - b|) {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) :
    Commute (smearedEvolution W H B) P := by
  have hsym : (H : E →ₗ[ℂ] E).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH
  set e := hsym.eigenvectorBasis rfl
  have hmap : ∀ (Q : E →L[ℂ] E), Commute H Q → ∀ i,
      H (Q (e i)) = (hsym.eigenvalues rfl i : ℂ) • Q (e i) := fun Q hQ i => by
    have h1 := DFunLike.congr_fun hQ.eq (e i)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
    have h2 : H (e i) = (hsym.eigenvalues rfl i : ℂ) • e i := hsym.apply_eigenvectorBasis rfl i
    rw [h1, h2, map_smul]
  set S := smearedEvolution W H B
  have hPP : ∀ x, P (P x) = P x := fun x => DFunLike.congr_fun hP.isIdempotentElem.eq x
  have h0 : (1 - P) * S * P = 0 := by
    refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun j => ?_)
    rw [OrthonormalBasis.coe_toBasis]
    refine InnerProductSpace.ext_inner_left_basis e.toBasis fun i => ?_
    rw [OrthonormalBasis.coe_toBasis]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      zero_apply, inner_zero_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.one_sub.isSelfAdjoint.star_eq,
      inner_smearedEvolution_eigenvector hW hH (hmap _ ((Commute.one_right H).sub_right hHP) i)
        (hmap _ hHP j) B]
    by_cases hφ : (1 - P) (e i) = 0
    · simp [hφ]
    by_cases hψ : P (e j) = 0
    · simp [hψ]
    rw [hfourier _ (hgap _ _ _ _ hφ hψ (hmap _ ((Commute.one_right H).sub_right hHP) i)
      (hmap _ hHP j) (by simp [hPP]) (hPP _)), zero_mul]
  have h1 : P * S * (1 - P) = 0 := by
    have hS : star S = S := (isSelfAdjoint_smearedEvolution W hH hB).star_eq
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hS, mul_assoc] using congr(star $h0)
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h0
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  exact h0.trans h1.symm

end LatticeDynamics
