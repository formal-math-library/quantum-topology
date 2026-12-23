/-
The fibres of the adjoint quotient as a family over the configurations.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.RootLift

/-!
# The family of the fibres

The fibres of the adjoint quotient on the slice are the zero sets of a polynomial map that depends
on the configuration.  Over distinct points it is a submersion, and the motions of the configuration
lift with linear growth.

## Main definition

* `FurtherProofs.SeidelSmith.fibreEquation`

## Main results

* `FurtherProofs.SeidelSmith.mem_fibre_iff_fibreEquation`
* `FurtherProofs.SeidelSmith.contDiff_fibreEquation`
* `FurtherProofs.SeidelSmith.surjective_fderiv_fibreEquation`
* `FurtherProofs.SeidelSmith.exists_lift_fibreEquation`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- The coefficients of a product of linear factors with smooth roots are smooth. -/
theorem contDiff_coeff_prod {𝕜 V ι : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {m : ℕ∞ω} (s : Finset ι) {a : ι → V → ℂ}
    (ha : ∀ i, ContDiff 𝕜 m (a i)) (k : ℕ) :
    ContDiff 𝕜 m fun x => (∏ i ∈ s, (X - C (a i x))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact contDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_X_zero, zero_mul]
      exact contDiff_const.sub ((ha i).mul (ih 0))
    · simp only [coeff_X_mul]
      exact (ih k).sub ((ha i).mul (ih (k + 1)))

/-- The derivative of the coefficients of a product of linear factors. -/
theorem hasDerivAt_coeff_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a t : ι → ℂ) (k : ℕ) :
    HasDerivAt (fun r : ℂ => (∏ i ∈ s, (X - C (a i + r * t i))).coeff k)
      (-(∑ i ∈ s, C (t i) * ∏ j ∈ s.erase i, (X - C (a j))).coeff k) 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using hasDerivAt_const (0 : ℂ) ((1 : ℂ[X]).coeff k)
  | insert i s hi ih =>
    have h1 : ∑ j ∈ insert i s, C (t j) * ∏ l ∈ (insert i s).erase j, (X - C (a l)) =
        C (t i) * ∏ l ∈ s, (X - C (a l)) +
          (X - C (a i)) * ∑ j ∈ s, C (t j) * ∏ l ∈ s.erase j, (X - C (a l)) := by
      rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Finset.erase_insert_of_ne hji.symm,
        Finset.prod_insert fun h => hi (Finset.mem_of_mem_erase h), mul_left_comm]
    have h2 : ∀ k, HasDerivAt (fun r : ℂ => (a i + r * t i) *
        (∏ j ∈ s, (X - C (a j + r * t j))).coeff k)
          (t i * (∏ l ∈ s, (X - C (a l))).coeff k + a i *
            -(∑ j ∈ s, C (t j) * ∏ l ∈ s.erase j, (X - C (a l))).coeff k) 0 := fun k => by
      have h := (((hasDerivAt_id (0 : ℂ)).mul_const (t i)).const_add (a i)).mul (ih k)
      refine h.congr_deriv ?_
      simp
    simp only [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, h1, coeff_add]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_X_zero, zero_mul]
      exact ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).sub (h2 0)).congr_deriv (by ring)
    · simp only [coeff_X_mul]
      exact ((ih k).sub (h2 (k + 1))).congr_deriv (by ring)

variable {n : ℕ}

/-- The normalised configuration: its mean is subtracted. -/
def centred (μ : Fin (2 * n) → ℂ) (k : Fin (2 * n)) : ℂ :=
  μ k - (∑ j, μ j) / (2 * n)

/-- The equation of the family of the fibres. -/
def fibreEquation (n : ℕ) (p : (Fin (2 * n) → ℂ) × Slice n) : Fin (2 * n - 1) → ℂ :=
  adjointQuotient n p.2 - fun k : Fin (2 * n - 1) => (∏ j, (X - C (centred p.1 j))).coeff k

/-- The normalised configuration has the sum zero. -/
theorem sum_centred (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) : ∑ k, centred μ k = 0 := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The fibre over a configuration is that over the normalised one. -/
theorem fibre_centred (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) : fibre n (centred μ) = fibre n μ := by
  rw [fibre, fibre, sum_centred hn]
  simp [centred]

/-- **The fibres are the zero sets of the equation.** -/
theorem mem_fibre_iff_fibreEquation (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) (y : Slice n) :
    y ∈ fibre n μ ↔ fibreEquation n (μ, y) = 0 := by
  rw [← fibre_centred hn, fibre_eq_preimage hn (sum_centred hn μ), fibreEquation, sub_eq_zero]
  rfl

/-- The normalised configuration is smooth. -/
theorem contDiff_centred (k : Fin (2 * n)) : ContDiff ℂ ω fun μ : Fin (2 * n) → ℂ => centred μ k :=
  (contDiff_apply _ _ k).sub ((ContDiff.sum fun j _ => contDiff_apply _ _ j).div_const _)

/-- The equation is polynomial. -/
theorem contDiff_fibreEquation (n : ℕ) : ContDiff ℂ ω (fibreEquation n) :=
  ((contDiff_adjointQuotient n).comp contDiff_snd).sub (contDiff_pi.2 fun k =>
    contDiff_coeff_prod _ (fun j => (contDiff_centred j).comp contDiff_fst) k)

/-- **The equation is a submersion along the fibres over distinct points.** -/
theorem surjective_fderiv_fibreEquation (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) {y : Slice n} (hy : fibreEquation n (μ, y) = 0) :
    Function.Surjective (fderiv ℂ (fun y => fibreEquation n (μ, y)) y) := by
  have h : (fun y => fibreEquation n (μ, y)) = fun y => adjointQuotient n y -
      fun k : Fin (2 * n - 1) => (∏ j, (X - C (centred μ j))).coeff k := rfl
  rw [h, fderiv_sub_const]
  refine (forall_surjective_fderiv_iff hn (sum_centred hn μ)).2 (fun i j hij => hμ ?_) y ?_
  · simpa [centred] using hij
  · rwa [fibre_centred hn, mem_fibre_iff_fibreEquation hn]

/-- The norm of the normalised configuration. -/
theorem norm_centred_le (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) : ‖centred μ‖ ≤ 2 * ‖μ‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h : ‖∑ j, μ j‖ ≤ 2 * n * ‖μ‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      norm_le_pi_norm μ j).trans ?_)
    simp
  have h1 : ‖(∑ j, μ j) / (2 * n : ℂ)‖ ≤ ‖μ‖ := by
    have h2 : (0 : ℝ) < 2 * n := by positivity
    rw [norm_div, div_le_iff₀' (by simpa using h2)]
    simpa using h
  exact (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm μ k) h1).trans (by linarith))

/-- **The motions of the configuration lift with linear growth.** -/
theorem exists_lift_fibreEquation (hn : 1 ≤ n) (R : ℝ) : ∃ K : ℝ, ∀ μ : Fin (2 * n) → ℂ,
    ‖μ‖ ≤ R → ∀ y, fibreEquation n (μ, y) = 0 → ∀ w, ∃ v,
      fderiv ℂ (fibreEquation n) (μ, y) (w, v) = 0 ∧ ‖v‖ ≤ K * (1 + ‖y‖) * ‖w‖ := by
  obtain ⟨K, hK⟩ := exists_lift_of_mem_fibre hn (2 * R)
  refine ⟨2 * |K|, fun μ hμ y hy w => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hK (centred μ) (sum_centred hn μ) (fun k => (norm_le_pi_norm _ k).trans
    ((norm_centred_le hn μ).trans (by linarith))) y
      (by rwa [fibre_centred hn, mem_fibre_iff_fibreEquation hn]) (centred w) (sum_centred hn w)
  refine ⟨v, ?_, ?_⟩
  · ext k
    have h := (hasDerivAt_pi.1 (((contDiff_fibreEquation n).differentiable (by simp)
      (μ, y)).hasFDerivAt.hasLineDerivAt (w, v))) k
    refine h.unique ?_
    have h1 := (hasDerivAt_pi.1 (((contDiff_adjointQuotient n).differentiable (by simp)
      y).hasFDerivAt.hasLineDerivAt v)) k
    have h2 := h1.sub (hasDerivAt_coeff_prod Finset.univ (centred μ) (centred w) k)
    rw [fderiv_adjointQuotient_apply, hv, sub_self] at h2
    have h3 : ∀ r j, centred (μ + r • w) j = centred μ j + r * centred w j := fun r j => by
      simp only [centred, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    simp only [← h3] at h2
    exact h2
  · have h1 : K * (1 + ‖y‖) * ‖centred w‖ ≤ |K| * (1 + ‖y‖) * (2 * ‖w‖) := by
      gcongr
      · exact le_abs_self K
      · exact norm_centred_le hn w
    exact hv'.trans (h1.trans (le_of_eq (by ring)))

end FurtherProofs.SeidelSmith
