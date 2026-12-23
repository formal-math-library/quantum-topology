/-
The double pole of the product of two sums over translates.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.PeriodSum

/-!
# The double pole of the product of two sums over translates

Each of the two sums over translates has a simple pole at the centre of the parallelogram, and the
integral of their product around it is a bilinear expression in their first two coefficients.

## Main results

* `FurtherTheorems.StateIntegral.boundaryIntegral_quotientSum`: the integral.
-/

noncomputable section

open Complex Filter Set Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ

/-- The theta function near its zero. -/
theorem theta_centre_add (u : ℂ) : theta τ ((1 + τ) / 2 + u) =
    (1 - wave (-u)) * (eulerProduct τ ((1 + τ) / 2 + u) * eulerProduct τ ((1 + τ) / 2 - u)) := by
  have h := eulerProduct_eq hτ (-((1 + τ) / 2 + u))
  have h1 : eulerProduct τ (-((1 + τ) / 2 + u) + τ) = eulerProduct τ ((1 + τ) / 2 - u) := by
    rw [← eulerProduct_add_int _ 1]
    push_cast
    ring_nf
  have h2 : wave (-((1 + τ) / 2 + u) + τ / 2) = -wave (-u) := by
    rw [show -((1 + τ) / 2 + u) + τ / 2 = 1 / 2 + -u - 1 by ring, wave_sub, wave_add, wave_half,
      wave_one, div_one, neg_one_mul]
  rw [h1, h2] at h
  rw [theta, h]
  ring

theorem theta_centre : theta τ ((1 + τ) / 2) = 0 := by
  have := theta_centre_add hτ 0
  rwa [add_zero, neg_zero, wave_zero, sub_self, zero_mul] at this

omit hτ in
theorem deriv_wave_zero (a : ℂ) : HasDerivAt (fun u => wave (a * u)) (2 * π * I * a) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).const_mul a).const_mul (2 * π * I) |>.cexp
  simpa [wave] using this

/-- The derivative of the theta function at its zero. -/
theorem deriv_theta_centre :
    deriv (theta τ) ((1 + τ) / 2) = 2 * π * I * eulerProduct τ ((1 + τ) / 2) ^ 2 := by
  have hE := differentiable_eulerProduct hτ
  have h1 : HasDerivAt (fun u => 1 - wave (-u)) (2 * π * I) 0 := by
    have := (deriv_wave_zero (-1)).const_sub 1
    simpa using this
  have h2 : DifferentiableAt ℂ (fun u => eulerProduct τ ((1 + τ) / 2 + u) *
      eulerProduct τ ((1 + τ) / 2 - u)) 0 :=
    ((hE.comp (by fun_prop)).mul (hE.comp (by fun_prop))) _
  have h3 := deriv_comp_const_add (theta τ) ((1 + τ) / 2) 0
  rw [add_zero] at h3
  rw [← h3, funext (theta_centre_add hτ)]
  refine (h1.mul h2.hasDerivAt).deriv.trans ?_
  simp only [neg_zero, wave_zero, sub_self, zero_mul, add_zero, sub_zero]
  ring

/-- The theta function without its zero. -/
def reducedTheta (τ : ℂ) : ℂ → ℂ := dslope (theta τ) ((1 + τ) / 2)

theorem differentiable_reducedTheta : Differentiable ℂ (reducedTheta τ) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).2 (differentiable_theta hτ).differentiableOn

theorem sub_mul_reducedTheta (z : ℂ) : (z - (1 + τ) / 2) * reducedTheta τ z = theta τ z := by
  have := sub_smul_dslope (theta τ) ((1 + τ) / 2) z
  rwa [theta_centre hτ, sub_zero, smul_eq_mul] at this

theorem reducedTheta_centre :
    reducedTheta τ ((1 + τ) / 2) = 2 * π * I * eulerProduct τ ((1 + τ) / 2) ^ 2 := by
  rw [reducedTheta, dslope_same, deriv_theta_centre hτ]

theorem reducedTheta_centre_ne_zero : reducedTheta τ ((1 + τ) / 2) ≠ 0 := by
  rw [reducedTheta_centre hτ]
  exact mul_ne_zero two_pi_I_ne_zero (pow_ne_zero 2 (eulerProduct_centre_ne_zero hτ))

/-- Up to an exponential the reduced theta function is even. -/
theorem deriv_reducedTheta_centre : deriv (reducedTheta τ) ((1 + τ) / 2) =
    -(π * I) * reducedTheta τ ((1 + τ) / 2) := by
  set f : ℂ → ℂ := fun u => wave (1 / 2 * u) * reducedTheta τ ((1 + τ) / 2 + u) with hf
  have heven (u : ℂ) : f (-u) = f u := by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [neg_zero]
    refine mul_left_cancel₀ hu ?_
    have h1 := sub_mul_reducedTheta hτ ((1 + τ) / 2 + u)
    have h2 := sub_mul_reducedTheta hτ ((1 + τ) / 2 + -u)
    rw [add_sub_cancel_left, theta_centre_add hτ] at h1 h2
    rw [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    have w1 : wave (1 / 2 * u) * wave (-u) = wave (1 / 2 * -u) := by
      rw [← wave_add]
      ring_nf
    have w2 : wave (1 / 2 * -u) * wave u = wave (1 / 2 * u) := by
      rw [← wave_add]
      ring_nf
    simp only [hf]
    rw [← sub_eq_add_neg]
    linear_combination (-wave (1 / 2 * -u)) * h2 - wave (1 / 2 * u) * h1 +
      eulerProduct τ ((1 + τ) / 2 + u) * eulerProduct τ ((1 + τ) / 2 - u) * (w1 + w2)
  have h0 : deriv f 0 = 0 := by
    have := deriv_comp_neg f 0
    rw [funext heven, neg_zero] at this
    linear_combination this / 2
  have h1 := (deriv_wave_zero (1 / 2)).mul (((differentiable_reducedTheta hτ).comp
    (by fun_prop : Differentiable ℂ fun u : ℂ => (1 + τ) / 2 + u)) 0).hasDerivAt
  have h2 := deriv_comp_const_add (reducedTheta τ) ((1 + τ) / 2) 0
  rw [add_zero] at h2
  have h3 := h0.symm.trans h1.deriv
  simp only [Function.comp_def, mul_zero, wave_zero, add_zero, one_mul] at h3
  rw [h2] at h3
  linear_combination -h3

/-- The sum over translates without its pole at the centre. -/
def reducedSum (τ : ℂ) (a b : ℤ) (M : ℕ) (z : ℂ) : ℂ := translateSum τ a b M z / reducedTheta τ z

theorem quotientSum_eq (a b : ℤ) (M : ℕ) (z : ℂ) :
    quotientSum τ a b M z = reducedSum τ a b M z / (z - (1 + τ) / 2) := by
  rw [quotientSum, reducedSum, ← sub_mul_reducedTheta hτ, div_div, mul_comm]

/-- In the parallelogram there is no other pole. -/
theorem reducedTheta_ne_zero {z : ℂ} (hz : z ∈ parallelogram τ) : reducedTheta τ z ≠ 0 := by
  rcases eq_or_ne z ((1 + τ) / 2) with rfl | h
  · exact reducedTheta_centre_ne_zero hτ
  intro h0
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have h1 := sub_mul_reducedTheta hτ (x + y * τ)
  rw [h0, mul_zero] at h1
  obtain ⟨m, n, rfl, rfl⟩ := exists_of_theta_eq_zero hτ h1.symm
  have int {m : ℤ} (h : (m : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) 1) : m = 0 := by
    have h1 : (-1 : ℝ) < m := by linarith [h.1]
    have h2 : (m : ℝ) < 1 := by linarith [h.2]
    have h1 : -1 < m := by exact_mod_cast h1
    have h2 : m < 1 := by exact_mod_cast h2
    lia
  refine h ?_
  rw [int hx, int hy]
  push_cast
  ring

theorem differentiableOn_reducedSum (a b : ℤ) (M : ℕ) :
    DifferentiableOn ℂ (reducedSum τ a b M) (parallelogram τ) :=
  (differentiable_translateSum hτ a b M).differentiableOn.div
    (differentiable_reducedTheta hτ).differentiableOn fun _ => reducedTheta_ne_zero hτ

theorem reducedSum_centre (a b : ℤ) (M : ℕ) : reducedSum τ a b M ((1 + τ) / 2) =
    jet ((1 + τ) / 2) 0 (translateSum τ a b M) /
      (2 * π * I * eulerProduct τ ((1 + τ) / 2) ^ 2) := by
  rw [reducedSum, reducedTheta_centre hτ]
  rfl

theorem deriv_reducedSum_centre (a b : ℤ) (M : ℕ) : deriv (reducedSum τ a b M) ((1 + τ) / 2) =
    jet ((1 + τ) / 2) 1 (translateSum τ a b M) / (2 * eulerProduct τ ((1 + τ) / 2) ^ 2) := by
  have h0 := reducedTheta_centre_ne_zero hτ
  have hP := eulerProduct_centre_ne_zero hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := deriv_fun_div (differentiable_translateSum hτ a b M ((1 + τ) / 2))
    (differentiable_reducedTheta hτ ((1 + τ) / 2)) h0
  refine h.trans ?_
  rw [deriv_reducedTheta_centre hτ, reducedTheta_centre hτ]
  simp only [jet, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have := I_ne_zero
  field_simp
  ring

/-- **The integral around the double pole.** -/
theorem boundaryIntegral_quotientSum (a b a' b' : ℤ) (M M' : ℕ) :
    boundaryIntegral τ (fun z => quotientSum τ a b M z * quotientSum (-τ⁻¹) a' b' M' (-τ⁻¹ * z)) =
      (jet ((1 + τ) / 2) 0 (translateSum τ a b M) *
          jet ((1 + -τ⁻¹) / 2) 1 (translateSum (-τ⁻¹) a' b' M') -
        τ * jet ((1 + τ) / 2) 1 (translateSum τ a b M) *
          jet ((1 + -τ⁻¹) / 2) 0 (translateSum (-τ⁻¹) a' b' M')) /
        (2 * eulerProduct τ ((1 + τ) / 2) ^ 2 * eulerProduct (-τ⁻¹) ((1 + -τ⁻¹) / 2) ^ 2) := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ' := im_neg_inv_pos hτ
  have hP := eulerProduct_centre_ne_zero hτ
  have hP' := eulerProduct_centre_ne_zero hτ'
  set σ := -τ⁻¹ with hσ
  have hσ0 : σ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h0)
  have hστ : σ * τ = -1 := by rw [hσ, neg_mul, inv_mul_cancel₀ h0]
  have hc : σ * ((1 + τ) / 2) + 1 = (1 + σ) / 2 := by linear_combination hστ / 2
  have hmaps : MapsTo (fun z => σ * z + 1) (parallelogram τ) (parallelogram σ) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, x, hx, ?_⟩
    push_cast
    linear_combination y * hστ
  have hd1 := differentiableOn_reducedSum hτ a b M
  have hd2 : DifferentiableOn ℂ (fun z => reducedSum σ a' b' M' (σ * z + 1) / σ)
      (parallelogram τ) :=
    ((differentiableOn_reducedSum hτ' a' b' M').comp (by fun_prop) hmaps).div_const σ
  have e : EqOn (fun z => quotientSum τ a b M z * quotientSum σ a' b' M' (σ * z))
      (fun z => reducedSum τ a b M z * (reducedSum σ a' b' M' (σ * z + 1) / σ) /
        (z - (1 + τ) / 2) ^ 2) (parallelogram τ \ {(1 + τ) / 2}) := fun z hz => by
    have hz' : z - (1 + τ) / 2 ≠ 0 := sub_ne_zero.2 hz.2
    have h1 := quotientSum_add_int (τ := σ) (a := a') (b := b') (M := M') (σ * z) 1
    rw [Int.cast_one] at h1
    simp only
    rw [← h1, quotientSum_eq hτ, quotientSum_eq hτ', ← hc, add_sub_add_right_eq_sub, ← mul_sub]
    field_simp
  have hn := parallelogram_mem_nhds hτ
  have d1 := (hd1.differentiableAt hn).hasDerivAt
  have d2 : HasDerivAt (fun z => reducedSum σ a' b' M' (σ * z + 1) / σ)
      (deriv (reducedSum σ a' b' M') ((1 + σ) / 2)) ((1 + τ) / 2) := by
    have h1 := ((differentiableOn_reducedSum hτ' a' b' M').differentiableAt
      (parallelogram_mem_nhds hτ')).hasDerivAt
    rw [← hc] at h1 ⊢
    have h2 := (h1.comp ((1 + τ) / 2)
      (((hasDerivAt_id ((1 + τ) / 2)).const_mul σ).add_const 1)).div_const σ
    refine h2.congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hσ0]
  have hd3 : DifferentiableOn ℂ (fun z => reducedSum τ a b M z *
      (reducedSum σ a' b' M' (σ * z + 1) / σ)) (parallelogram τ) := hd1.mul hd2
  have d3 := (show HasDerivAt (fun z => reducedSum τ a b M z *
      (reducedSum σ a' b' M' (σ * z + 1) / σ)) _ _ from d1.mul d2).deriv
  rw [boundaryIntegral_congr hτ e, boundaryIntegral_div_sq hτ hd3, d3, hc,
    deriv_reducedSum_centre hτ, deriv_reducedSum_centre hτ', reducedSum_centre hτ,
    reducedSum_centre hτ']
  have hτσ : τ = -σ⁻¹ := by rw [hσ, inv_neg, inv_inv, neg_neg]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have := I_ne_zero
  generalize jet ((1 + τ) / 2) 0 _ = A at *
  generalize jet ((1 + τ) / 2) 1 _ = B at *
  generalize jet ((1 + σ) / 2) 0 _ = C at *
  generalize jet ((1 + σ) / 2) 1 _ = D at *
  generalize eulerProduct τ _ = P at *
  generalize eulerProduct σ _ = Q at *
  rw [hτσ]
  field_simp
  ring

end FurtherTheorems.StateIntegral

end
