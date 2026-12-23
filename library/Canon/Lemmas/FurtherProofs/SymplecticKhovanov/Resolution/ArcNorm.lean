/-
The matrices over small arcs are small.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SplitForm

/-!
# The matrices over small arcs

## Main results

* `SymplecticKhovanov.exists_norm_arcMatrices_le`: they are small when the arc and the three points
  are near zero.
-/

open Matrix Metric FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

namespace SymplecticKhovanov

/-- Matrices are bounded by their norms for the metrics of a compact set of projections. -/
theorem exists_norm_sq_le_blockAdjoint {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS : IsCompact S) :
    ∃ c > 0, ∀ P ∈ S, ∀ b, c * ‖b‖ ^ 2 ≤ (b * blockAdjoint P b).trace.re := by
  have h1 : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      (x.2 * blockAdjoint x.1 x.2).trace.re := by
    simp only [blockAdjoint_eq]
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h2 := (contDiffAt_trace_mul_adjoint (x := (splitMetric 1 x.1, x.2))
      (posDef_splitMetric one_pos x.1).isUnit).continuousAt
    have h3 : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
        (splitMetric 1 x.1, x.2) :=
      ((contDiff_splitMetric.comp (contDiff_const.prodMk contDiff_fst)).prodMk
        contDiff_snd).continuous
    exact ContinuousAt.comp (f := fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      (splitMetric 1 x.1, x.2)) h2 h3.continuousAt
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun P hP => hP.elim⟩
  obtain ⟨y, hy, hmin⟩ := (hS.prod (isCompact_sphere 0 1)).exists_isMinOn
    (hne.prod (NormedSpace.sphere_nonempty.2 zero_le_one)) h1.continuousOn
  have h2 : 0 < (y.2 * blockAdjoint y.1 y.2).trace.re := by
    rw [blockAdjoint_eq]
    exact trace_mul_adjoint_pos (posDef_splitMetric one_pos y.1)
      (ne_zero_of_mem_unit_sphere ⟨_, hy.2⟩)
  refine ⟨_, h2, fun P hP b => ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hb' := norm_pos_iff.2 hb
  have h3 := hmin (show (P, ‖b‖⁻¹ • b) ∈ S ×ˢ sphere 0 1 from ⟨hP, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb'.ne']⟩)
  simp only [mem_ofPred_eq, blockAdjoint_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h3
  calc _ ≤ ‖b‖⁻¹ * ‖b‖⁻¹ * (b * blockAdjoint P b).trace.re * ‖b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = _ := by field_simp

/-- **The matrices over arcs are small** when the arc and the three points are near zero. -/
theorem exists_norm_arcMatrices_le {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS : IsCompact S) :
    ∃ C > 0, ∀ P ∈ S, P.trace = 1 → ∀ {p r x : ℂ} {m : Matrix (Fin 2) (Fin 2) ℂ},
      m ∈ arcMatrices P p r {x} → ‖m‖ ≤ C * (‖x‖ + ‖x ^ 2 + p‖ + √‖x ^ 3 + p * x - r‖) := by
  obtain ⟨c, hc, h1⟩ := exists_norm_sq_le_blockAdjoint hS
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun P => (‖P‖ + ‖1 - P‖ : ℝ))
    (by fun_prop)
  refine ⟨|M| + 2 * (√c)⁻¹, by positivity, ?_⟩
  rintro P hP htr p r _ _ ⟨x, rfl, b, ζ, hb, hζ, rfl⟩
  have htr' : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  have h2 : ‖(blockAdjoint P b * b).trace‖ = ‖x ^ 3 + p * x - r‖ := by
    have h2 := congrArg (fun m => ‖m.trace‖) hζ
    simp only [Matrix.trace_smul, htr', smul_eq_mul, mul_one, norm_mul, norm_neg] at h2
    rwa [Circle.norm_coe, one_mul] at h2
  have h3 : ∀ {b'}, (b' * blockAdjoint P b').trace = (blockAdjoint P b * b).trace →
      ‖b'‖ ≤ (√c)⁻¹ * √‖x ^ 3 + p * x - r‖ := fun {b'} h3 => by
    have h4 : c * ‖b'‖ ^ 2 ≤ ‖x ^ 3 + p * x - r‖ :=
      (h1 P hP b').trans ((Complex.re_le_norm _).trans_eq (by rw [h3, h2]))
    have h5 := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)] at h5
    rwa [le_inv_mul_iff₀ (Real.sqrt_pos.2 hc)]
  have h4 := h3 (b' := b) (Matrix.trace_mul_comm _ _)
  have h5 := h3 (b' := blockAdjoint P b) (by rw [blockAdjoint_blockAdjoint])
  have h6 := (le_abs_self _).trans' (le_of_eq_of_le (Real.norm_of_nonneg (by positivity)).symm
    (hM P hP))
  have h7 : ‖P‖ ≤ |M| := (le_add_of_nonneg_right (norm_nonneg _)).trans h6
  have h8 : ‖1 - P‖ ≤ |M| := (le_add_of_nonneg_left (norm_nonneg _)).trans h6
  have h9 : ‖-x • (1 - P) + (x ^ 2 + p) • P + b + (ζ : ℂ) • blockAdjoint P b‖ ≤
      ‖x‖ * ‖1 - P‖ + ‖x ^ 2 + p‖ * ‖P‖ + ‖b‖ + ‖blockAdjoint P b‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add ?_ (norm_smul_le _ _))) _)) ?_)
    · rw [← norm_neg x]
      exact norm_smul_le _ _
    · refine (norm_smul_le _ _).trans_eq ?_
      rw [Circle.norm_coe, one_mul]
  have h10 := mul_le_mul_of_nonneg_left h8 (norm_nonneg x)
  have h11 := mul_le_mul_of_nonneg_left h7 (norm_nonneg (x ^ 2 + p))
  have h12 : 0 ≤ (√c)⁻¹ := by positivity
  have h13 := mul_nonneg h12 (norm_nonneg x)
  have h14 := mul_nonneg h12 (norm_nonneg (x ^ 2 + p))
  have h15 := mul_nonneg (abs_nonneg M) (Real.sqrt_nonneg ‖x ^ 3 + p * x - r‖)
  refine h9.trans ?_
  nlinarith

end SymplecticKhovanov
