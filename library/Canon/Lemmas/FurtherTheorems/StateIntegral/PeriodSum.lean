/-
A pair of rays and the parallelogram of the two periods.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.CentreExpansion
import Canon.Lemmas.FurtherTheorems.StateIntegral.Contour

/-!
# From two rays to the parallelogram of the periods

A product of a function with the period `1` and a function with the period `τ`, integrated along the
rays in the directions `τ` and `1`, is the integral around the parallelogram of the two sums over
translates.  For the integrand of the figure-eight knot this product of sums has one double pole.

## Main results

* `FurtherTheorems.StateIntegral.integral_rays_eq`: the integral over the rays.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- An integral over a half-line in terms of the sum over the translates by natural numbers. -/
theorem integral_Ioi_eq_of_hasSum {h k : ℝ → ℂ} {C : ℝ} (hh : Continuous h)
    (hC : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖h (t + n)‖ ≤ C * Real.exp (-n))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun n : ℕ => h (t + n)) (k t)) :
    ∫ t in Ioi (0 : ℝ), h t = ∫ t in (0 : ℝ)..1, k t := by
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 0 (by simp))
    simpa using this
  have hint : IntegrableOn h (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul (C * Real.exp 1))
      hh.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h1 := Nat.floor_le (mem_Ioi.1 ht).le
    have h2 := Nat.lt_floor_add_one t
    have := hC ⌊t⌋₊ (t - ⌊t⌋₊) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at this
    refine this.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
  have hs : HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..1, h (t + n)) (∫ t in (0 : ℝ)..1, k t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => C * Real.exp (-n))
      (fun n => (by fun_prop : Continuous fun t => h (t + n)).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun t ht => hC n t ?_)
      (Eventually.of_forall fun t _ => Real.summable_exp_neg_nat.mul_left C) ?_
      (Eventually.of_forall fun t ht => hk t ?_)
    · rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    · exact intervalIntegrable_const
    · rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint
    tendsto_natCast_atTop_atTop) (hs.tendsto_sum_nat.congr fun N => ?_)
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := h)
    (a := fun n : ℕ => (n : ℝ)) (n := N) fun n _ => hh.intervalIntegrable _ _
  rw [Nat.cast_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_comp_add_right (fun t => h t)]
  push_cast
  rw [zero_add, add_comm]

theorem integral_sub_mul {u v w : ℝ → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hv : Continuous v) : ∫ t in (0 : ℝ)..1, (u t - w t) * v t =
      (∫ t in (0 : ℝ)..1, u t * v t) - ∫ t in (0 : ℝ)..1, w t * v t := by
  rw [← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t => u t * v t).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => w t * v t).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => sub_mul _ _ _

/-- The function with the parameters `a`, `b`, translated by `-M τ`. -/
def translate (τ : ℂ) (a b : ℤ) (M : ℕ) (z : ℂ) : ℂ := term τ a b (-M) z / theta τ z

/-- The sum of its translates by multiples of `τ`. -/
def quotientSum (τ : ℂ) (a b : ℤ) (M : ℕ) (z : ℂ) : ℂ := translateSum τ a b M z / theta τ z

section

variable {τ : ℂ} {a b : ℤ} {M : ℕ}

theorem translate_add_int (z : ℂ) (k : ℤ) : translate τ a b M (z + k) = translate τ a b M z := by
  rw [translate, translate, term_add_int, theta_add_int]

theorem quotientSum_add_int (z : ℂ) (k : ℤ) :
    quotientSum τ a b M (z + k) = quotientSum τ a b M z := by
  rw [quotientSum, quotientSum, translateSum_add_int, theta_add_int]

variable (hτ : 0 < τ.im)

include hτ

theorem translate_add (n : ℕ) (z : ℂ) :
    translate τ a b M (z + n * τ) = term τ a b (n - M) z / theta τ z := by
  rw [translate, ← term_div_theta hτ, ← term_div_theta hτ (n - M)]
  push_cast
  ring_nf

theorem hasSum_translate (z : ℂ) :
    HasSum (fun n : ℕ => translate τ a b M (z + n * τ)) (quotientSum τ a b M z) := by
  simp only [translate_add hτ]
  exact (summable_term hτ a b M z).hasSum.div_const _

theorem quotientSum_add (z : ℂ) :
    quotientSum τ a b M (z + τ) = quotientSum τ a b M z - translate τ a b M z := by
  have h := (hasSum_translate (a := a) (b := b) (M := M) hτ z).summable.tsum_eq_zero_add
  rw [(hasSum_translate hτ z).tsum_eq, Nat.cast_zero, zero_mul, add_zero] at h
  rw [h, add_sub_cancel_left, ← (hasSum_translate hτ (z + τ)).tsum_eq]
  refine tsum_congr fun n => ?_
  push_cast
  ring_nf

theorem theta_mul_ne_zero (t : ℝ) : theta τ (t * τ) ≠ 0 := fun h => by
  obtain ⟨m, -, hm, -⟩ := exists_of_theta_eq_zero hτ (x := 0) (y := t) (by simpa using h)
  have : (2 * m + 1 : ℝ) = 0 := by linarith
  have : 2 * m + 1 = 0 := by exact_mod_cast this
  lia

theorem theta_ofReal_ne_zero (t : ℝ) : theta τ t ≠ 0 := fun h => by
  obtain ⟨-, m, -, hm⟩ := exists_of_theta_eq_zero hτ (x := t) (y := 0) (by simpa using h)
  have : (2 * m + 1 : ℝ) = 0 := by linarith
  have : 2 * m + 1 = 0 := by exact_mod_cast this
  lia

theorem continuous_translate_mul : Continuous fun t : ℝ => translate τ a b M (t * τ) :=
  ((differentiable_term hτ a b (-M)).continuous.comp (by fun_prop)).div
    ((differentiable_theta hτ).continuous.comp (by fun_prop)) (theta_mul_ne_zero hτ)

/-- An integral along the ray in the direction `τ`. -/
theorem integral_ray_translate {φ : ℝ → ℂ} (hφ : Continuous φ) (hφ' : Function.Periodic φ 1) :
    ∫ t in Ioi (0 : ℝ), φ t * translate τ a b M (t * τ) =
      ∫ t in (0 : ℝ)..1, φ t * quotientSum τ a b M (t * τ) := by
  have hE (n : ℕ) (t : ℝ) : φ (t + n) * translate τ a b M ((t + n : ℝ) * τ) =
      φ t * translate τ a b M (t * τ + n * τ) := by
    have := hφ'.nat_mul n t
    rw [mul_one] at this
    rw [this]
    push_cast
    ring_nf
  obtain ⟨C, hC⟩ := exists_norm_term_le hτ a b M τ.im
  have hcont : Continuous fun t : ℝ => φ t / theta τ (t * τ) :=
    hφ.div ((differentiable_theta hτ).continuous.comp (by fun_prop)) (theta_mul_ne_zero hτ)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hcont.continuousOn
  refine integral_Ioi_eq_of_hasSum (C := B * C) (hφ.mul (continuous_translate_mul hτ))
    (fun n t ht => ?_) fun t _ => ?_
  · rw [hE, translate_add hτ, mul_div_left_comm, mul_comm, norm_mul, mul_assoc]
    refine mul_le_mul (hB t ht) (hC n _ ?_) (norm_nonneg _) ((norm_nonneg _).trans (hB t ht))
    rw [im_ofReal_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hτ]
    exact mul_le_of_le_one_left hτ.le ht.2
  · simp only [hE]
    exact (hasSum_translate hτ _).mul_left _

end

/-- **The integral over two rays** in the directions `τ` and `1` of a product of a function with the
period `1` and one with the period `τ`. -/
theorem integral_rays_eq {τ : ℂ} (hτ : 0 < τ.im) (a b a' b' : ℤ) (M M' : ℕ) :
    (∫ t in Ioi (0 : ℝ), translate τ a b M t * translate (-τ⁻¹) a' b' M' (-τ⁻¹ * t)) -
        ∫ t in Ioi (0 : ℝ), translate τ a b M (t * τ) *
          translate (-τ⁻¹) a' b' M' (-τ⁻¹ * (t * τ)) * τ =
      boundaryIntegral τ fun z =>
        quotientSum τ a b M z * quotientSum (-τ⁻¹) a' b' M' (-τ⁻¹ * z) := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ' := im_neg_inv_pos hτ
  set σ := -τ⁻¹ with hσ
  have hστ : σ * τ = -1 := by rw [hσ, neg_mul, inv_mul_cancel₀ h0]
  have e0 (t : ℝ) : σ * (t * τ) = (-t : ℝ) := by
    push_cast
    linear_combination t * hστ
  -- the two integrals over rays
  have c1 : Continuous fun t : ℝ => translate τ a b M t :=
    ((differentiable_term hτ a b (-M)).continuous.comp continuous_ofReal).div
      ((differentiable_theta hτ).continuous.comp continuous_ofReal) (theta_ofReal_ne_zero hτ)
  have c2 : Continuous fun t : ℝ => translate σ a' b' M' (σ * (t * τ)) := by
    simp only [e0]
    exact ((differentiable_term hτ' a' b' (-M')).continuous.comp (by fun_prop)).div
      ((differentiable_theta hτ').continuous.comp (by fun_prop))
      fun t => theta_ofReal_ne_zero hτ' (-t)
  have i1 := integral_ray_translate (a := a') (b := b') (M := M') hτ' c1 fun t => by
    have := translate_add_int (τ := τ) (a := a) (b := b) (M := M) t 1
    push_cast at this ⊢
    exact this
  have i2 := integral_ray_translate (a := a) (b := b) (M := M) hτ c2 fun t => by
    have := translate_add_int (τ := σ) (a := a') (b := b') (M := M') (-t : ℝ) (-1)
    simp only [e0]
    push_cast at this ⊢
    rw [← this]
    ring_nf
  -- the sums on the sides
  have s1 (t : ℝ) : quotientSum τ a b M (1 + t * τ) = quotientSum τ a b M (t * τ) := by
    have := quotientSum_add_int (τ := τ) (a := a) (b := b) (M := M) (t * τ) 1
    rwa [Int.cast_one, add_comm] at this
  have s2 (t : ℝ) : quotientSum τ a b M (τ + t) = quotientSum τ a b M t - translate τ a b M t := by
    rw [add_comm, quotientSum_add hτ]
  have s3 (t : ℝ) : quotientSum σ a' b' M' (σ * (1 + t * τ)) =
      quotientSum σ a' b' M' (σ * (t * τ)) - translate σ a' b' M' (σ * (t * τ)) := by
    rw [← quotientSum_add hτ']
    ring_nf
  have s4 (t : ℝ) : quotientSum σ a' b' M' (σ * (τ + t)) = quotientSum σ a' b' M' (t * σ) := by
    have := quotientSum_add_int (τ := σ) (a := a') (b := b') (M := M') (t * σ) (-1)
    rw [← this]
    congr 1
    push_cast
    linear_combination hστ
  have k1 : Continuous fun t : ℝ => quotientSum τ a b M t :=
    ((differentiable_translateSum hτ a b M).continuous.comp continuous_ofReal).div
      ((differentiable_theta hτ).continuous.comp continuous_ofReal) (theta_ofReal_ne_zero hτ)
  have k2 : Continuous fun t : ℝ => quotientSum τ a b M (t * τ) :=
    ((differentiable_translateSum hτ a b M).continuous.comp (by fun_prop)).div
      ((differentiable_theta hτ).continuous.comp (by fun_prop)) (theta_mul_ne_zero hτ)
  have k3 : Continuous fun t : ℝ => quotientSum σ a' b' M' (t * σ) :=
    ((differentiable_translateSum hτ' a' b' M').continuous.comp (by fun_prop)).div
      ((differentiable_theta hτ').continuous.comp (by fun_prop)) (theta_mul_ne_zero hτ')
  have k4 : Continuous fun t : ℝ => quotientSum σ a' b' M' (σ * (t * τ)) := by
    simp only [e0]
    exact ((differentiable_translateSum hτ' a' b' M').continuous.comp (by fun_prop)).div
      ((differentiable_theta hτ').continuous.comp (by fun_prop))
      fun t => theta_ofReal_ne_zero hτ' (-t)
  have s5 (t : ℝ) : quotientSum σ a' b' M' (σ * t) = quotientSum σ a' b' M' (t * σ) := by
    rw [mul_comm]
  have s6 (t : ℝ) : translate σ a' b' M' (σ * t) = translate σ a' b' M' (t * σ) := by
    rw [mul_comm]
  have j1 := integral_sub_mul k1 c1 k3
  have j2 := integral_sub_mul k4 c2 k2
  have comm (f g : ℝ → ℂ) : ∫ t in (0 : ℝ)..1, f t * g t = ∫ t in (0 : ℝ)..1, g t * f t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  simp only [boundaryIntegral, s1, s2, s3, s4, s5, s6, intervalIntegral.integral_mul_const,
    integral_mul_const]
  rw [i1, j1, comm (fun t => quotientSum τ a b M (t * τ)), j2,
    comm (fun t => quotientSum τ a b M (t * τ)), ← i2]
  simp only [mul_comm (translate σ a' b' M' _)]
  ring

end FurtherTheorems.StateIntegral

end
