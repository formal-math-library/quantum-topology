import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterMatrices

/-!
# Curves in the spheres of self-adjoint matrices

## Main definitions

* `SeidelSmith.poleVector`: the poles of the sphere for a projection.

## Main results

* `SeidelSmith.exists_curve_metricPauli`: the tangent vectors of the spheres.
* `SeidelSmith.exists_curve_blockMatrix`: those of the spheres in blocks at the poles.
-/

open Matrix FurtherProofs.SeidelSmith
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace SeidelSmith

/-- The trace of a product of Hermitian matrices of trace zero. -/
theorem trace_pauli_mul (v u : EuclideanSpace ℝ (Fin 3)) :
    (pauli v * pauli u).trace = (2 * ⟪v, u⟫ : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [pauli_apply, Matrix.trace_fin_two]
  ring_nf
  simp

/-- The trace of a product of self-adjoint matrices of trace zero. -/
theorem trace_metricPauli_mul {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef)
    (v u : EuclideanSpace ℝ (Fin 3)) :
    (metricPauli h v * metricPauli h u).trace = (2 * ⟪v, u⟫ : ℝ) := by
  have h1 : metricPauli h v * metricPauli h u =
      (posRoot h)⁻¹ * (pauli v * pauli u * posRoot h) := by
    simp only [metricPauli, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (posRoot h) (posRoot h)⁻¹, posRoot_mul_inv hh, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, posRoot_mul_inv hh, Matrix.mul_one,
    trace_pauli_mul]

/-- A curve in the unit sphere with a given velocity. -/
theorem exists_curve_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v u : E}
    (hv : ‖v‖ = 1) (hu : ⟪v, u⟫ = 0) :
    ∃ γ : ℝ → E, γ 0 = v ∧ (∀ t, ‖γ t‖ = 1) ∧ HasDerivAt γ u 0 := by
  refine ⟨fun t => (√(1 + t ^ 2 * ‖u‖ ^ 2))⁻¹ • (v + t • u), by simp, fun t => ?_, ?_⟩
  · have h1 : ‖v + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hu, norm_smul, hv, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    beta_reduce
    rw [← h1, Real.sqrt_sq (norm_nonneg _), norm_smul, norm_inv, norm_norm]
    refine inv_mul_cancel₀ fun h2 => ?_
    rw [h2] at h1
    nlinarith [sq_nonneg (t * ‖u‖)]
  · have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖u‖ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖u‖ ^ 2)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2 * ‖u‖ ^ 2))⁻¹) 0 0 := by
      simpa using (h1.sqrt (by simp)).fun_inv (by simp)
    have h3 : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    exact (h2.fun_smul h3).congr_deriv (by simp)

/-- **The tangent vectors of the spheres.** -/
theorem exists_curve_metricPauli {h M : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hM : (h * M).IsHermitian) (hM0 : M.trace = 0)
    (hvM : (metricPauli h v * M).trace = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = v ∧ (∀ t, ‖γ t‖ = 1) ∧
      HasDerivAt (fun t => metricPauli h (γ t)) M 0 := by
  obtain ⟨u, rfl⟩ := exists_metricPauli_eq hh hM hM0
  rw [trace_metricPauli_mul hh, Complex.ofReal_eq_zero, mul_eq_zero,
    or_iff_right two_ne_zero] at hvM
  obtain ⟨γ, h1, h2, h3⟩ := exists_curve_sphere hv hvM
  exact ⟨γ, h1, h2, ((pauli.hasFDerivAt.comp_hasDerivAt 0 h3).const_mul _).mul_const _⟩

/-- The poles of the sphere of self-adjoint matrices: multiples of the reflection that is `1` on the
kernel of `P`. -/
def poleVector (σ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  metricCoord (splitMetric 1 P) (σ • (1 - P - P))

/-- The poles depend smoothly on the projection. -/
theorem contDiff_poleVector (σ : ℝ) : ContDiff ℝ ∞ (poleVector σ) :=
  contDiff_iff_contDiffAt.2 fun P => by
    have h1 : ContDiff ℝ ∞ fun P : Matrix (Fin 2) (Fin 2) ℂ => σ • (1 - P - P) :=
      ((contDiff_const.sub contDiff_id).sub contDiff_id).const_smul σ
    have h2 := contDiff_splitMetric.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
    have h3 := (contDiffAt_metricCoord (posDef_splitMetric one_pos P) (σ • (1 - P - P))).comp P
      (h2.prodMk h1).contDiffAt
    exact h3

section Pole

variable {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

theorem splitPauli_poleVector (σ : ℝ) : splitPauli P (poleVector σ P) = σ • (1 - P - P) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h := posDef_splitMetric one_pos P
  have h1 := isHermitian_splitMetric_mul_one_sub hP
  obtain ⟨v, hv⟩ := exists_metricPauli_eq h (m := σ • (1 - P - P)) (by
    have h2 : splitMetric 1 P * (1 - P - P) =
        splitMetric 1 P * (1 - P) + splitMetric 1 P * (1 - P) - splitMetric 1 P := by
      noncomm_ring
    rw [Matrix.mul_smul, h2]
    exact ((h1.add h1).sub h.isHermitian).smul (IsSelfAdjoint.all σ)) (by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num)
  rw [poleVector, ← hv, metricCoord_metricPauli h]
  rfl

theorem norm_poleVector {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖poleVector σ P‖ = 1 := by
  have h1 := det_metricPauli (posDef_splitMetric one_pos P) (poleVector σ P)
  have h2 : (1 - P - P).det = -1 := by
    have h2 := det_smul_add_smul_add htr hdet 1 (-1) 0
    simpa [← sub_eq_add_neg] using h2
  rw [← splitPauli, splitPauli_poleVector htr hdet, ← Complex.coe_smul, Matrix.det_smul, h2] at h1
  have h3 : ‖poleVector σ P‖ ^ 2 = 1 := by
    have h3 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h4 : ((‖poleVector σ P‖ ^ 2 : ℝ) : ℂ) = (σ ^ 2 : ℝ) := by
      rw [← neg_neg ((‖poleVector σ P‖ ^ 2 : ℝ) : ℂ), ← h1]
      simp
    rw [Complex.ofReal_injective h4, h3]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

/-- The entry at the poles. -/
theorem splitEntry_pole {v : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (hσ : splitPauli P v = σ • (1 - P - P)) : splitEntry P v = σ := by
  have hP := mul_self_of_trace_eq_one htr hdet
  rw [splitEntry, hσ, Matrix.mul_smul, Matrix.mul_sub, one_sub_mul_one_sub hP, one_sub_mul_self hP,
    sub_zero, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr]
  norm_num

/-- **The tangent vectors of the spheres in blocks** at the poles. -/
theorem exists_curve_blockMatrix {b : Matrix (Fin 2) (Fin 2) ℂ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) {σ : ℝ} (hσ : splitPauli P v = σ • (1 - P - P)) (hb : P * b * (1 - P) = b)
    {a e β γ' : ℝ → ℝ} (ha : Differentiable ℝ a) (he : Differentiable ℝ e)
    (hβ : Differentiable ℝ β) (hγ' : Differentiable ℝ γ') (h0 : β σ ≠ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = v ∧ (∀ t, ‖γ t‖ = 1) ∧
      HasDerivAt (fun t => blockMatrix P (splitPauli P (γ t)) (a (splitEntry P (γ t)))
        (e (splitEntry P (γ t))) (β (splitEntry P (γ t))) (γ' (splitEntry P (γ t))))
        (b + (γ' σ / β σ) • blockAdjoint P b) 0 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have hc := blockAdjoint_upper hP hb
  have hK := isHermitian_add_blockAdjoint P b
  generalize blockAdjoint P b = c at hc hK ⊢
  have hb1 : (1 - P) * b = 0 := by
    rw [← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
  have hb2 : b * P = 0 := by
    rw [← hb, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hc1 : P * c = 0 := by
    rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul]
  have hc2 : c * (1 - P) = 0 := by
    rw [← hc, Matrix.mul_assoc, h1, Matrix.mul_zero]
  let M := (β σ)⁻¹ • (b + c)
  have hM1 : ((1 - P) * M).trace = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_add, hb1, zero_add, Matrix.trace_smul, Matrix.trace_mul_comm,
      hc2, Matrix.trace_zero, smul_zero]
  have hM2 : (P * M).trace = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_add, hc1, add_zero, Matrix.trace_smul, Matrix.trace_mul_comm,
      hb2, Matrix.trace_zero, smul_zero]
  have hM3 : β σ • (P * M * (1 - P)) = b := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, hc1, add_zero, hb, smul_smul,
      mul_inv_cancel₀ h0, one_smul]
  have hM4 : γ' σ • ((1 - P) * M * P) = (γ' σ / β σ) • c := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, hb1, zero_add, hc, smul_smul,
      div_eq_mul_inv]
  obtain ⟨γ, h4, h5, h6⟩ := exists_curve_metricPauli (posDef_splitMetric one_pos P) (M := M) hv
    (by
      rw [Matrix.mul_smul]
      exact hK.smul (IsSelfAdjoint.all (β σ)⁻¹)) (by
      rw [← Matrix.one_mul M, ← sub_add_cancel 1 P, Matrix.add_mul, Matrix.trace_add, hM1, hM2,
        add_zero]) (by
      change (splitPauli P v * M).trace = 0
      rw [hσ, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, hM1, hM2,
        sub_zero, smul_zero])
  refine ⟨γ, h4, h5, ?_⟩
  have h7 : HasDerivAt (fun t => splitEntry P (γ t)) 0 0 := by
    have h7 := (Complex.reLm.comp ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).comp
      (LinearMap.mulLeft ℝ (1 - P)))).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h6
    exact h7.congr_deriv (congrArg Complex.re hM1)
  have h8 : splitEntry P (γ 0) = σ := by
    rw [h4]
    exact splitEntry_pole htr hdet hσ
  have h9 : ∀ {f : ℝ → ℝ}, Differentiable ℝ f →
      HasDerivAt (fun t => f (splitEntry P (γ t))) 0 0 := fun hf =>
    ((hf _).hasDerivAt.comp 0 h7).congr_deriv (mul_zero _)
  have h10 := ((((h9 ha).smul_const (1 - P)).fun_add ((h9 he).smul_const P)).fun_add
    ((h9 hβ).fun_smul ((h6.const_mul P).mul_const (1 - P)))).fun_add
    ((h9 hγ').fun_smul ((h6.const_mul (1 - P)).mul_const P))
  refine h10.congr_deriv ?_
  rw [h8, hM3, hM4]
  simp

end Pole

end SeidelSmith
