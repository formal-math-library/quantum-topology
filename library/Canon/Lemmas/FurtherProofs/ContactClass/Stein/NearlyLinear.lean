/-
Real linear functions on the plane of complex dimension two that are nearly complex linear.
-/
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Nearly complex linear functions

The derivative of a generic combination of peak functions at a boundary point is nearly a multiple
of the derivative of `ρ`, or nearly complex linear on the complex tangent line.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_apply_eq_of_large`: the first case.
* `FurtherProofs.ContactClass.Stein.exists_apply_eq_of_small`: the second case.
-/

open scoped ComplexConjugate

namespace FurtherProofs.ContactClass.Stein

/-- A real linear map of the plane near the identity is onto. -/
theorem surjective_of_norm_sub_le {Φ : ℂ →ₗ[ℝ] ℂ} (h : ∀ μ, ‖Φ μ - μ‖ ≤ ‖μ‖ / 2) :
    Function.Surjective Φ := by
  refine LinearMap.surjective_of_injective ((injective_iff_map_eq_zero Φ).2 fun μ hμ => ?_)
  have := h μ
  rw [hμ, zero_sub, norm_neg] at this
  exact norm_le_zero_iff.1 (by linarith)

variable {L : ℂ × ℂ →L[ℂ] ℂ} {D : ℂ × ℂ →L[ℝ] ℂ} {f : ℂ} {S m : ℝ} {n τ : ℂ × ℂ}

/-- **A large value.**  If `D` is nearly `S f L`, it is onto and takes the value `f` at a vector on
which the real part of `L` is positive. -/
theorem exists_apply_eq_of_large (hS : 0 < S) (hf : f ≠ 0) (hn : L n = 1)
    (hD : ∀ v, ‖D v - S * L v * f‖ ≤ m * ‖v‖) (hm : 2 * (m * ‖n‖) ≤ S * ‖f‖) :
    Function.Surjective D ∧ ∃ v, D v = f ∧ 0 < (L v).re := by
  have hSf : 0 < S * ‖f‖ := mul_pos hS (norm_pos_iff.2 hf)
  have hSf' : (S * f : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hS.ne') hf
  let Φ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun μ => D (μ • n) / (S * f)
      map_add' := fun μ ν => by rw [add_smul, map_add, add_div]
      map_smul' := fun r μ => by
        rw [smul_assoc, map_smul, RingHom.id_apply, Complex.real_smul, Complex.real_smul,
          mul_div_assoc] }
  have hΦ : ∀ μ, ‖Φ μ - μ‖ ≤ ‖μ‖ / 2 := fun μ => by
    have h1 : Φ μ - μ = (D (μ • n) - S * L (μ • n) * f) / (S * f) := by
      change D (μ • n) / (S * f) - μ = _
      rw [map_smul L, hn, smul_eq_mul, mul_one, mul_right_comm, sub_div,
        mul_div_cancel_left₀ _ hSf']
    rw [h1, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.le, div_le_iff₀ hSf]
    refine (hD _).trans ?_
    rw [norm_smul]
    nlinarith [norm_nonneg μ]
  have hsurj := surjective_of_norm_sub_le hΦ
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := hsurj (w / (S * f))
    exact ⟨μ • n, (div_left_inj' hSf').1 hμ⟩
  · obtain ⟨μ, hμ⟩ := hsurj (f / (S * f))
    refine ⟨μ • n, (div_left_inj' hSf').1 hμ, ?_⟩
    have h1 := hΦ μ
    have h2 : f / (S * f) = ((S⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [hμ, h2] at h1
    rw [map_smul, hn, smul_eq_mul, mul_one]
    by_contra! hre
    have h3 : ‖μ‖ ^ 2 < ‖((S⁻¹ : ℝ) : ℂ) - μ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      have : 0 < S⁻¹ := inv_pos.2 hS
      nlinarith
    nlinarith [norm_nonneg μ, norm_nonneg (((S⁻¹ : ℝ) : ℂ) - μ)]

/-- **A small value.**  If `D` is nearly complex linear and not zero on the line of `τ`, on which
`L` vanishes, it is onto, takes every value at a vector on which `L` is one, and turns the line
forward. -/
theorem exists_apply_eq_of_small (hn : L n = 1) (hτ : L τ = 0) (hτ0 : D τ ≠ 0)
    (hD : ∀ μ : ℂ, ‖D (μ • τ) - μ * D τ‖ ≤ ‖μ‖ * ‖D τ‖ / 4) :
    Function.Surjective D ∧ (∃ v, D v = f ∧ 0 < (L v).re) ∧
      ∀ μ : ℂ, μ ≠ 0 → 0 < (conj (D (μ • τ)) * D (Complex.I • μ • τ)).im := by
  let Φ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun μ => D (μ • τ) / D τ
      map_add' := fun μ ν => by rw [add_smul, map_add, add_div]
      map_smul' := fun r μ => by
        rw [smul_assoc, map_smul, RingHom.id_apply, Complex.real_smul, Complex.real_smul,
          mul_div_assoc] }
  have hΦ : ∀ μ, ‖Φ μ - μ‖ ≤ ‖μ‖ / 2 := fun μ => by
    have h1 : Φ μ - μ = (D (μ • τ) - μ * D τ) / D τ := by
      change D (μ • τ) / D τ - μ = _
      field_simp
    rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 hτ0)]
    refine (hD _).trans ?_
    nlinarith [mul_nonneg (norm_nonneg μ) (norm_nonneg (D τ))]
  have hsurj := surjective_of_norm_sub_le hΦ
  have hline : ∀ w, ∃ μ : ℂ, D (μ • τ) = w := fun w => by
    obtain ⟨μ, hμ⟩ := hsurj (w / D τ)
    exact ⟨μ, (div_left_inj' hτ0).1 hμ⟩
  refine ⟨fun w => ?_, ?_, fun μ hμ => ?_⟩
  · obtain ⟨μ, hμ⟩ := hline w
    exact ⟨_, hμ⟩
  · obtain ⟨μ, hμ⟩ := hline (f - D n)
    refine ⟨n + μ • τ, by rw [map_add, hμ]; ring, ?_⟩
    rw [map_add, map_smul, hn, hτ]
    simp
  · set a := μ * D τ with ha
    obtain ⟨e, he⟩ : ∃ e, D (μ • τ) = a + e := ⟨_, (add_sub_cancel _ _).symm⟩
    obtain ⟨e', he'⟩ : ∃ e', D (Complex.I • μ • τ) = Complex.I * a + e' :=
      ⟨_, (add_sub_cancel _ _).symm⟩
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (mul_ne_zero hμ hτ0)
    have h1 : ‖e‖ ≤ ‖a‖ / 4 := by
      have := hD μ
      rw [he, add_sub_cancel_left] at this
      rwa [ha, norm_mul]
    have h2 : ‖e'‖ ≤ ‖a‖ / 4 := by
      have := hD (Complex.I * μ)
      rw [mul_smul, he', mul_assoc, ← ha, add_sub_cancel_left, norm_mul, Complex.norm_I,
        one_mul] at this
      rwa [ha, norm_mul]
    have h3 : (conj (D (μ • τ)) * D (Complex.I • μ • τ)).im =
        ‖a‖ ^ 2 + (conj a * e' + conj e * (Complex.I * a) + conj e * e').im := by
      rw [he, he', Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have h4 : ‖conj a * e' + conj e * (Complex.I * a) + conj e * e'‖ ≤
        ‖a‖ * (‖a‖ / 4) + ‖a‖ / 4 * ‖a‖ + ‖a‖ / 4 * (‖a‖ / 4) := by
      refine norm_add₃_le.trans ?_
      simp only [norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul]
      gcongr
    have h5 := (abs_le.1 (Complex.abs_im_le_norm
      (conj a * e' + conj e * (Complex.I * a) + conj e * e'))).1
    rw [h3]
    nlinarith

end FurtherProofs.ContactClass.Stein
