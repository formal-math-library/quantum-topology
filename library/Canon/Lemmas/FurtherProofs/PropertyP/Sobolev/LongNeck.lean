/-
The inequality of Sobolev on a framed four-manifold made of two parts of known manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# The inequality of Sobolev on manifolds of two parts

A manifold with a long neck is covered by two parts, each identified with a part of a manifold which
does not depend on the length of the neck.  So one constant in the inequality of Sobolev serves all
lengths.

## Main results

* `FurtherProofs.PropertyP.IsSobolevPiece.of_two_parts`: the inequality for two parts.
* `FurtherProofs.PropertyP.IsSobolevPiece.of_neckHalves`: on a manifold with a long neck.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- A bound of the slopes of the steps. -/
private def stepSlope : ℝ≥0 := exists_bound_deriv_stepCutoff.choose.toNNReal

private theorem abs_deriv_stepCutoff_le (r t : ℝ) : |deriv (stepCutoff r) t| ≤ stepSlope :=
  (exists_bound_deriv_stepCutoff.choose_spec.2 r t).trans (Real.le_coe_toNNReal _)

/-- The constant of a manifold of two parts, with frames of `n` fields, separated by a function of
slope at most `D`, if `C` is the constant of the parts. -/
def twoPartsConst (n : ℕ) (D C : ℝ≥0) : ℝ≥0 := C * (2 * (2 * (1 + n * (stepSlope * D) ^ 2))) ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The squares of a cut-off which is a function of `σ`. -/
private theorem sq_comp_le (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) {D : ℝ≥0} {x : M}
    (hD : ∀ i, |frameDeriv e i σ x| ≤ D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t, |ψ t| ≤ 1) (h1 : ∀ t, |deriv ψ t| ≤ stepSlope) :
    ‖ψ (σ x)‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i (fun y => ψ (σ y)) x‖ₑ ^ 2 ≤
      (1 + Fintype.card ι * (stepSlope * D) ^ 2 : ℝ≥0) := by
  have hle {a : ℝ} {b : ℝ≥0} (hab : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow]
    gcongr
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hab).trans_eq ENNReal.ofReal_coe_nnreal
  rw [ENNReal.coe_add]
  refine add_le_add ((hle (b := 1) (h0 _)).trans_eq (by simp))
    ((Finset.sum_le_sum fun i _ => hle (b := stepSlope * D) ?_).trans (le_of_eq (by simp)))
  have h2 : frameDeriv e i (fun y => ψ (σ y)) x = deriv ψ (σ x) * frameDeriv e i σ x := by
    show mfderiv I 𝓘(ℝ) (ψ ∘ σ) x (e i x) = _
    rw [mfderiv_comp x (hψ.contMDiff.mdifferentiable (by simp) _)
      (hσ.mdifferentiable (by simp) x), mfderiv_eq_fderiv]
    show fderiv ℝ ψ (σ x) (frameDeriv e i σ x) = _
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [h2, abs_mul, NNReal.coe_mul]
  exact mul_le_mul (h1 _) (hD i) (abs_nonneg _) (NNReal.coe_nonneg _)

/-- **The inequality of Sobolev on a manifold of two parts.** -/
theorem IsSobolevPiece.of_two_parts (he : IsMeasurableFrame I e)
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) {D C : ℝ≥0} (hD : ∀ x i, |frameDeriv e i σ x| ≤ D)
    (h1 : IsSobolevPiece I e {x | σ x ≤ 1} C) (h2 : IsSobolevPiece I e {x | -1 ≤ σ x} C) :
    IsSobolevPiece I e univ (twoPartsConst (Fintype.card ι) D C) := by
  set ψ : Bool → ℝ → ℝ := fun b t => stepCutoff 0 (if b then t else -t)
  have hψ (b : Bool) : ContDiff ℝ ∞ (ψ b) := by
    cases b
    · exact (contDiff_stepCutoff 0).comp contDiff_neg
    · exact contDiff_stepCutoff 0
  have hψ' (b : Bool) (t : ℝ) : |deriv (ψ b) t| ≤ stepSlope := by
    cases b
    · show |deriv (fun t => stepCutoff 0 (-t)) t| ≤ _
      rw [deriv_comp_neg, abs_neg]
      exact abs_deriv_stepCutoff_le 0 (-t)
    · exact abs_deriv_stepCutoff_le 0 t
  refine of_cutoffs he (κ := Bool) (χ := fun b x => ψ b (σ x))
    (T := fun b => if b then {x | σ x ≤ 1} else {x | -1 ≤ σ x})
    (fun b => (hψ b).contMDiff.comp hσ) (fun x _ => ?_) (fun x => ?_) (fun b => ?_) fun b => ?_
  · rcases le_total (σ x) 0 with h | h
    · exact ⟨true, stepCutoff_eq_one h⟩
    · exact ⟨false, stepCutoff_eq_one (neg_nonpos.2 h)⟩
  · rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => sq_comp_le hσ (hD x) (hψ b)
      (fun t => abs_stepCutoff_le_one _ _) (hψ' b)).trans (le_of_eq ?_)
    simp [mul_add]
  · cases b
    · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
        (isClosed_le continuous_const hσ.continuous))
      by_contra h
      exact hx (stepCutoff_eq_zero (by
        have h3 : σ x < -1 := not_le.1 h
        simp only [Bool.false_eq_true, if_false]
        linarith))
    · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
        (isClosed_le hσ.continuous continuous_const))
      by_contra h
      exact hx (stepCutoff_eq_zero (by
        have h3 : 1 < σ x := not_le.1 h
        simp only [if_true]
        linarith))
  · cases b
    · exact h2
    · exact h1

variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [T2Space L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R]
  {e₁ : ι → (x : L) → TangentSpace I x} {e₂ : ι → (x : R) → TangentSpace I x}
  {j₁ : OpenPartialHomeomorph L M} {j₂ : OpenPartialHomeomorph R M} {s₁ : L → ℝ} {s₂ : R → ℝ}

/-- **The inequality of Sobolev on a manifold with a long neck**: the constant does not depend on
the length of the neck. -/
theorem IsSobolevPiece.of_neckHalves (he : IsLocalFrameOn I E ∞ e univ)
    (he₁ : IsLocalFrameOn I E ∞ e₁ univ) (he₂ : IsLocalFrameOn I E ∞ e₂ univ) {C : ℝ≥0}
    (hL : IsSobolevPiece I e₁ univ C) (hR : IsSobolevPiece I e₂ univ C) {T : ℝ} (hT : 1 < T)
    (hσ : IsNeckTimeFunction G e σ) (h₁ : IsNeckHalf G e₁ e j₁ s₁ σ T)
    (h₂ : IsNeckHalf G e₂ e j₂ s₂ (fun x => -σ x) T) :
    IsSobolevPiece I e univ (twoPartsConst (Fintype.card ι) 1 C) := by
  refine of_two_parts (isMeasurableFrame he) hσ.contMDiff (fun x i => hσ.abs_frameDeriv_le i x)
    ((hL.comp (isMeasurableFrame he₁) h₁.identification.symm).mono (fun x hx => ?_) le_rfl)
    ((hR.comp (isMeasurableFrame he₂) h₂.identification.symm).mono (fun x hx => ?_) le_rfl)
  · rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, h₁.target_eq]
    exact lt_of_le_of_lt hx hT
  · rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, h₂.target_eq]
    exact lt_of_le_of_lt (neg_le.1 hx) hT

end FurtherProofs.PropertyP
