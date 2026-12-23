/-
The vertical tangent vectors of spheres of matrices at their poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereCurves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SplitForm

/-!
# Spheres of matrices at their poles

## Main results

* `SymplecticKhovanov.crossMatrix_poleVector`: the matrices at the poles.
* `SymplecticKhovanov.exists_curve_crossMatrix`: curves with given vertical tangent vectors.
-/

open Function Matrix Set SeidelSmith
open FurtherProofs.SeidelSmith
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

/-- The matrices at the poles. -/
theorem crossMatrix_poleVector (σ : ℝ) (a e q : ℂ) :
    crossMatrix P (splitPauli P (poleVector σ P)) a e q = a • (1 - P) + e • P := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 : P * (1 - P - P) * (1 - P) = 0 := by
    rw [Matrix.mul_sub P (1 - P), mul_one_sub_self hP, hP, zero_sub, Matrix.neg_mul,
      mul_one_sub_self hP, neg_zero]
  have h2 : (1 - P) * (1 - P - P) * P = 0 := by
    rw [Matrix.mul_sub (1 - P), one_sub_mul_self hP, sub_zero, one_sub_mul_one_sub hP,
      one_sub_mul_self hP]
  rw [crossMatrix, splitPauli_poleVector htr hdet, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, h1, h2, smul_zero, add_zero, smul_zero, add_zero]

/-- **The vertical tangent vectors at the poles.** -/
theorem exists_curve_crossMatrix {b : Matrix (Fin 2) (Fin 2) ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : P * b * (1 - P) = b) {a e q : ℝ → ℂ} (ha : Differentiable ℝ a) (he : Differentiable ℝ e)
    (hq : Differentiable ℝ q) (h0 : q σ ≠ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = poleVector σ P ∧ (∀ t, ‖γ t‖ = 1) ∧
      HasDerivAt (fun t => crossMatrix P (splitPauli P (γ t)) (a (splitEntry P (γ t)))
        (e (splitEntry P (γ t))) (q (splitEntry P (γ t))))
        (b + (q σ / conj (q σ)) • blockAdjoint P b) 0 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have hb' : P * ((q σ)⁻¹ • b) * (1 - P) = (q σ)⁻¹ • b := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hb]
  have hc := blockAdjoint_upper hP hb'
  have hK := isHermitian_add_blockAdjoint P ((q σ)⁻¹ • b)
  have hbc : b + (q σ / conj (q σ)) • blockAdjoint P b =
      q σ • ((q σ)⁻¹ • b + blockAdjoint P ((q σ)⁻¹ • b)) := by
    rw [blockAdjoint_complex_smul, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul,
      map_inv₀, div_eq_mul_inv]
  rw [hbc]
  generalize (q σ)⁻¹ • b = b at hb' hc hK ⊢
  generalize blockAdjoint P b = c at hc hK ⊢
  have hb1 : (1 - P) * b = 0 := by
    rw [← hb', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
  have hb2 : b * P = 0 := by
    rw [← hb', Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hc1 : P * c = 0 := by
    rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul]
  have hc2 : c * (1 - P) = 0 := by
    rw [← hc, Matrix.mul_assoc, h1, Matrix.mul_zero]
  have hM1 : ((1 - P) * (b + c)).trace = 0 := by
    rw [Matrix.mul_add, hb1, zero_add, Matrix.trace_mul_comm, hc2, Matrix.trace_zero]
  have hM2 : (P * (b + c)).trace = 0 := by
    rw [Matrix.mul_add, hc1, add_zero, Matrix.trace_mul_comm, hb2, Matrix.trace_zero]
  have hM3 : P * (b + c) * (1 - P) + (1 - P) * (b + c) * P = b + c := by
    rw [Matrix.mul_add, Matrix.mul_add, hc1, hb1, add_zero, zero_add, hb', hc]
  have hσ' := splitPauli_poleVector htr hdet σ
  obtain ⟨γ, h4, h5, h6⟩ := exists_curve_metricPauli (posDef_splitMetric one_pos P) (M := b + c)
    (norm_poleVector htr hdet hσ) hK (by
      rw [← Matrix.one_mul (b + c), ← sub_add_cancel 1 P, Matrix.add_mul, Matrix.trace_add, hM1,
        hM2, add_zero]) (by
      change (splitPauli P (poleVector σ P) * (b + c)).trace = 0
      rw [hσ', Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, hM1, hM2,
        sub_zero, smul_zero])
  refine ⟨γ, h4, h5, ?_⟩
  have h7 : HasDerivAt (fun t => splitEntry P (γ t)) 0 0 := by
    have h7 := (Complex.reLm.comp ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).comp
      (LinearMap.mulLeft ℝ (1 - P)))).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h6
    exact h7.congr_deriv (congrArg Complex.re hM1)
  have h8 : splitEntry P (γ 0) = σ := by
    rw [h4]
    exact splitEntry_pole htr hdet hσ'
  have h9 : ∀ {f : ℝ → ℂ}, Differentiable ℝ f →
      HasDerivAt (fun t => f (splitEntry P (γ t))) 0 0 := fun hf =>
    ((hf _).hasDerivAt.scomp 0 h7).congr_deriv (zero_smul _ _)
  have h10 := (((h9 ha).smul_const (1 - P)).fun_add ((h9 he).smul_const P)).fun_add
    ((h9 hq).fun_smul (((h6.const_mul P).mul_const (1 - P)).fun_add
      ((h6.const_mul (1 - P)).mul_const P)))
  refine h10.congr_deriv ?_
  rw [h8, hM3]
  simp

end SymplecticKhovanov
