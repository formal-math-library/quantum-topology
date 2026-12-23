/-
Smooth logarithms on star-shaped sets.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth logarithms

A smooth function without zeros on a compact star-shaped set has a smooth logarithm there.

## Main results

* `SymplecticKhovanov.exists_contDiff_inv_eq`: smooth inverses.
* `SymplecticKhovanov.exists_contDiff_exp_eq`: smooth logarithms.
-/

open SeidelSmith Set
open scoped ComplexConjugate ContDiff

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → ℂ}

/-- The inverse of a function without zeros on a compact set extends to a smooth function. -/
theorem exists_contDiff_inv_eq (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g x = (f x)⁻¹ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hf.continuous.norm.pow 2).continuousOn
  have hδ : 0 < ‖f x₀‖ ^ 2 := pow_pos (norm_pos_iff.2 (h0 x₀ hx₀)) 2
  have h1 : ContDiff ℝ ∞ fun x => truncation (‖f x₀‖ ^ 2) (‖f x‖ ^ 2) :=
    (contDiff_truncation _).comp (hf.norm_sq ℝ)
  refine ⟨fun x => (truncation (‖f x₀‖ ^ 2) (‖f x‖ ^ 2))⁻¹ • conj (f x),
    (h1.inv fun x => (truncation_pos hδ _).ne').smul (Complex.conjCLE.contDiff.comp hf),
    fun x hx => ?_⟩
  have h2 : truncation (‖f x₀‖ ^ 2) (‖f x‖ ^ 2) = ‖f x‖ ^ 2 := truncation_of_le hδ (hmin hx)
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_comm, ← h2]
  rfl

/-- **Smooth logarithms.** -/
theorem exists_contDiff_exp_eq (hK : IsCompact K) (hs : StarConvex ℝ 0 K) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, Complex.exp (g x) = f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, fun x hx => hx.elim⟩
  have h1 := h0 0 (hs.mem hne)
  obtain ⟨r, hr, hrf⟩ := exists_contDiff_inv_eq hK hf h0
  have hψ : ContDiff ℝ ∞ fun p : E × ℝ => r (p.2 • p.1) * fderiv ℝ f (p.2 • p.1) p.1 := by
    have h2 : ContDiff ℝ ∞ fun p : E × ℝ => p.2 • p.1 := contDiff_snd.smul contDiff_fst
    exact (hr.comp h2).mul (((hf.fderiv_right (m := ∞) (by simp)).comp h2).clm_apply contDiff_fst)
  refine ⟨fun x => Complex.log (f 0) + ∫ t in (0 : ℝ)..1, r (t • x) * fderiv ℝ f (t • x) x,
    contDiff_const.add (contDiff_intervalIntegral_of_contDiff hψ), fun x hx => ?_⟩
  have hc : Continuous fun t : ℝ => r (t • x) * fderiv ℝ f (t • x) x :=
    hψ.continuous.comp (Continuous.prodMk_right x)
  have h2 : ∀ t, HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, r (τ • x) * fderiv ℝ f (τ • x) x)
      (r (t • x) * fderiv ℝ f (t • x) x) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f (t • x) x) t := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => t • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    exact (hf.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t h3
  have h4 := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (f := fun t => f (t • x) * Complex.exp (-∫ τ in (0 : ℝ)..t, r (τ • x) * fderiv ℝ f (τ • x) x))
    (fun t _ => ((h3 t).mul (h2 t).neg.cexp).continuousAt.continuousWithinAt) (fun t ht => by
      refine ((h3 t).mul (h2 t).neg.cexp).hasDerivWithinAt.congr_deriv ?_
      have h4 := hs.smul_mem hx ht.1 ht.2.le
      rw [hrf _ h4]
      field_simp [h0 _ h4]
      ring) 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, intervalIntegral.integral_same, neg_zero, Complex.exp_zero,
    mul_one] at h4
  rw [Complex.exp_add, Complex.exp_log h1, ← h4, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

end SymplecticKhovanov
