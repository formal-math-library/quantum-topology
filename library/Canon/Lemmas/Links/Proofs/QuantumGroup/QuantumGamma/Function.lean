import Canon.Lemmas.FurtherTheory.StateIntegral.PhiPlane
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SineProduct
import Canon.Lemmas.StateIntegral.BetaKappa
import Canon.Lemmas.StateIntegral.PhiProduct
import Canon.Published.QuantumGroup.QuantumGamma

/-!
# Properties of the quantum gamma function

The functional equation, the reflection formula, the value at `1` and the zeros and poles of
`Published.QuantumGroup.quantumGamma` follow from those of Faddeev's quantum dilogarithm.

## Main results

* `Published.Links.QuantumGamma.quantumGamma_add_one`: the functional equation.
* `Published.Links.QuantumGamma.quantumGamma_mul_quantumGamma`: the reflection formula.
* `Published.Links.QuantumGamma.quantumGamma_one`: the value at `1`.
* `Published.Links.QuantumGamma.exists_norm_quantumGamma_le`: a bound on a vertical strip.
-/

noncomputable section

open Complex StateIntegral Published.QuantumGroup
open _root_.QuantumGroup.SixJAsymptotic (sineProd sineProd_self)

namespace Published.Links.QuantumGamma

variable {r : ℝ} {z : ℂ}

/-- The argument of the quantum dilogarithm in the quantum gamma function. -/
def dilogPoint (r : ℝ) (z : ℂ) : ℂ := I * (z - (r + 1) / 2) / √r

theorem dilogPoint_re (r : ℝ) (z : ℂ) : (dilogPoint r z).re = -z.im / √r := by
  simp [dilogPoint, div_ofReal_re]

theorem dilogPoint_im (r : ℝ) (z : ℂ) : (dilogPoint r z).im = (z.re - (r + 1) / 2) / √r := by
  simp [dilogPoint, div_ofReal_im]

theorem quantumGamma_eq (r : ℝ) (z : ℂ) : quantumGamma r z =
    √r * (2 * Real.sin (Real.pi / r)) ^ (1 - z) *
      exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) *
      faddeevPhi (√r)⁻¹ 0 / faddeevPhi (√r)⁻¹ (dilogPoint r z) :=
  rfl

section
variable (hr : 1 < r)
include hr

theorem sqrt_pos : 0 < √r := Real.sqrt_pos.2 (one_pos.trans hr)

theorem sq_sqrt : ((√r : ℝ) : ℂ) ^ 2 = r := by
  rw [← ofReal_pow, Real.sq_sqrt (one_pos.trans hr).le]

theorem sin_pos : 0 < Real.sin (Real.pi / r) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (one_pos.trans hr))
    (div_lt_self Real.pi_pos hr)

theorem halfWidth_eq : ((√r)⁻¹ + (√r)⁻¹⁻¹) / 2 = (r + 1) / 2 / √r := by
  have h := sqrt_pos hr
  rw [inv_inv]
  field_simp
  rw [Real.sq_sqrt (one_pos.trans hr).le]
  ring

/-- The strip `0 < re z < r + 1` corresponds to the strip of the quantum dilogarithm. -/
theorem abs_im_dilogPoint_lt (h0 : 0 < z.re) (h1 : z.re < r + 1) :
    |(dilogPoint r z).im| < ((√r)⁻¹ + (√r)⁻¹⁻¹) / 2 := by
  have h := sqrt_pos hr
  rw [dilogPoint_im, halfWidth_eq hr, abs_div, abs_of_pos h, div_lt_div_iff_of_pos_right h, abs_lt]
  constructor <;> linarith

theorem differentiableAt_quantumGamma (h0 : 0 < z.re) (h1 : z.re < r + 1) :
    DifferentiableAt ℂ (quantumGamma r) z := by
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (sqrt_pos hr)
  have h := abs_im_dilogPoint_lt hr h0 h1
  have h2 : (2 * Real.sin (Real.pi / r) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (sin_pos hr).ne')
  refine DifferentiableAt.div (((DifferentiableAt.const_mul ?_ _).mul (by fun_prop)).mul_const _)
    ((differentiableAt_faddeevPhi hb h).comp z (f := dilogPoint r) (by unfold dilogPoint; fun_prop))
    (faddeevPhi_ne_zero hb h)
  exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl h2)

theorem quantumGamma_eq_zero_iff :
    quantumGamma r z = 0 ↔ faddeevPhi (√r)⁻¹ (dilogPoint r z) = 0 := by
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (sqrt_pos hr)
  have h2 : (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - z) ≠ 0 := fun h =>
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (sin_pos hr).ne') (cpow_eq_zero_iff _ _ |>.1 h).1
  have h3 : faddeevPhi (√r)⁻¹ 0 ≠ 0 := faddeevPhi_ne_zero hb (by
    rw [zero_im, abs_zero]; positivity)
  have h4 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_pos hr).ne'
  rw [quantumGamma_eq, div_eq_zero_iff, or_iff_right]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h2) (exp_ne_zero _)) h3

/-- `Γ_r(z + 1) = [z] Γ_r(z)` when `[z]` is not `0`. -/
theorem quantumGamma_add_one (hz : sin (Real.pi * z / r) ≠ 0) :
    quantumGamma r (z + 1) = sin (Real.pi * z / r) / Real.sin (Real.pi / r) * quantumGamma r z := by
  have hs := sqrt_pos hr
  have hb : 0 < (√r)⁻¹ := inv_pos.2 hs
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hr).ne'
  have hs0 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h2 : (2 * Real.sin (Real.pi / r) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (sin_pos hr).ne')
  have hstep : phiStep (√r)⁻¹ = (√r)⁻¹ := by
    have h1 : 1 ≤ √r := Real.one_le_sqrt.2 hr.le
    rw [phiStep, inv_inv, min_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)]
  -- the factor of the functional equation of the quantum dilogarithm
  have h3 : 2 * Real.pi * ((√r)⁻¹ : ℝ) * (I * (z - r / 2) / √r) =
      2 * (Real.pi * z / r * I) - Real.pi * I := by
    push_cast
    rw [← sq_sqrt hr]
    field_simp
  have h4 : 1 + exp (2 * (Real.pi * z / r * I) - Real.pi * I) =
      2 * sin (Real.pi * z / r) * exp (Real.pi * z / r * I - Real.pi / 2 * I) := by
    rw [exp_sub, exp_pi_mul_I, two_mul, exp_add, exp_sub, exp_pi_div_two_mul_I, sin, neg_mul,
      exp_neg]
    have h5 := exp_ne_zero (Real.pi * z / r * I)
    field_simp
    ring_nf
  have h5 := faddeevPhi_sub_half hb (z := I * (z - r / 2) / √r) (by
    rw [hstep, h3, h4]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz) (exp_ne_zero _))
  rw [hstep, h3, h4, ofReal_inv,
    show I * (z - r / 2) / √r - (√r : ℂ)⁻¹ / 2 * I = dilogPoint r z by rw [dilogPoint]; ring,
    show I * (z - r / 2) / √r + (√r : ℂ)⁻¹ / 2 * I = dilogPoint r (z + 1) by
      rw [dilogPoint]; ring] at h5
  have h6 : exp (-Real.pi * I * (z + 1 - (r + 1) / 2) ^ 2 / (2 * r)) *
      exp (Real.pi * z / r * I - Real.pi / 2 * I) =
      exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have h7 : (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - z) =
      (2 * Real.sin (Real.pi / r)) ^ (1 - (z + 1)) * (2 * Real.sin (Real.pi / r)) := by
    nth_rewrite 3 [← cpow_one (2 * Real.sin (Real.pi / r) : ℂ)]
    rw [← cpow_add _ _ h2, sub_add_eq_sub_sub, sub_add_cancel]
  rw [quantumGamma_eq, quantumGamma_eq, h5, h7, ← h6]
  have h8 := exp_ne_zero (Real.pi * z / r * I - Real.pi / 2 * I)
  have h9 := right_ne_zero_of_mul h2
  generalize exp (Real.pi * z / r * I - Real.pi / 2 * I) = E at *
  generalize faddeevPhi (√r)⁻¹ (dilogPoint r (z + 1)) = F at *
  generalize sin (Real.pi * z / r) = S at *
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · field_simp

end

/-- The reflection formula in the strip of the quantum dilogarithm. -/
theorem quantumGamma_mul_quantumGamma (hr : 1 < r) (h0 : 0 < z.re) (h1 : z.re < r + 1) :
    quantumGamma r z * quantumGamma r (r + 1 - z) =
      r * (2 * Real.sin (Real.pi / r)) ^ (1 - r : ℂ) := by
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (sqrt_pos hr)
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hr).ne'
  have hs : (2 * Real.sin (Real.pi / r) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (sin_pos hr).ne')
  have h2 := abs_im_dilogPoint_lt hr h0 h1
  have h3 := faddeevPhi_mul_neg' hb h2
  have h4 := mul_ne_zero (faddeevPhi_ne_zero hb h2)
    (faddeevPhi_ne_zero hb (z := -dilogPoint r z) (by rwa [neg_im, abs_neg]))
  have h5 : exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) ^ 2 =
      exp (Real.pi * I * dilogPoint r z ^ 2) := by
    rw [← exp_nat_mul, dilogPoint, div_pow, sq_sqrt hr]
    congr 1
    push_cast
    rw [mul_pow, I_sq]
    field_simp
  rw [quantumGamma_eq, quantumGamma_eq,
    show dilogPoint r (r + 1 - z) = -dilogPoint r z by rw [dilogPoint, dilogPoint]; ring,
    show (r + 1 - z - (r + 1) / 2) ^ 2 = (z - (r + 1) / 2) ^ 2 by ring, div_mul_div_comm,
    div_eq_iff h4, h3, ← h5, show (1 - r : ℂ) = (1 - z) + (1 - (r + 1 - z)) by ring,
    cpow_add _ _ hs, ← sq_sqrt hr]
  generalize (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - z) = A
  generalize (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - (_ + 1 - z)) = B
  ring

/-- `Γ_r` is positive at `1`. -/
theorem exists_quantumGamma_one_eq (hr : 1 < r) : ∃ y : ℝ, 0 < y ∧ quantumGamma r 1 = y := by
  have hs := sqrt_pos hr
  have hb : 0 < (√r)⁻¹ := inv_pos.2 hs
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hr).ne'
  have hs0 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h1 : dilogPoint r 1 = ((1 - r) / 2 / √r : ℝ) * I := by
    rw [dilogPoint]
    push_cast
    ring
  have h2 := abs_im_dilogPoint_lt (z := 1) hr (by simp) (by simp; linarith)
  rw [h1, im_ofReal_mul, I_im, mul_one] at h2
  obtain ⟨y, hy, h3⟩ := exists_faddeevPhi_mul_I hb h2
  refine ⟨√r / y, div_pos hs hy, ?_⟩
  have h4 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [quantumGamma_eq, sub_self, cpow_zero, mul_one, h1, h3, faddeevPhi_zero hb, ofReal_div,
    mul_assoc, ← exp_add, mul_div_mul_comm, ← exp_sub]
  rw [show _ - _ = (0 : ℂ) from ?_, exp_zero, mul_one]
  push_cast
  rw [← sq_sqrt hr]
  field_simp
  ring

/-- `Γ_r(1) = 1` at a natural level. -/
theorem quantumGamma_one {r : ℕ} (hr : 1 < r) : quantumGamma r 1 = 1 := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hs := sqrt_pos hr'
  have hb : 0 < (√(r : ℝ))⁻¹ := inv_pos.2 hs
  have hr0 : ((r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hr').ne'
  have hs0 : ((√(r : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hsin : (Real.sin (Real.pi / r) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sin_pos hr').ne'
  -- the values at the integers
  have h1 : ∀ n : ℕ, n < r →
      quantumGamma r (n + 1) = sineProd r n / Real.sin (Real.pi / r) ^ n * quantumGamma r 1 := by
    intro n hn
    induction n with
    | zero => simp [sineProd]
    | succ n ih =>
      have h2 : 0 < Real.sin (Real.pi * (n + 1) / r) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [mul_div_assoc]
        refine mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (by positivity)).2 ?_)
        exact_mod_cast hn
      have h3 := quantumGamma_add_one (z := n + 1) hr' (by exact_mod_cast ofReal_ne_zero.2 h2.ne')
      rw [Nat.cast_succ, h3, ih (by omega), sineProd, sineProd, Finset.prod_range_succ]
      push_cast
      rw [pow_succ]
      field_simp
  obtain ⟨y, hy, h2⟩ := exists_quantumGamma_one_eq hr'
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h3 := quantumGamma_mul_quantumGamma (z := 1) hr' (by simp) (by simp; linarith)
  have h4 := h1 n n.lt_succ_self
  have h5 : (1 - ((n + 1 : ℕ) : ℝ) : ℂ) = -(n : ℂ) := by push_cast; ring
  rw [add_sub_cancel_right, h5, cpow_neg, cpow_natCast, mul_pow] at h3
  rw [sineProd_self] at h4
  push_cast at h3 h4 h2 hsin ⊢
  rw [h4, h2] at h3
  have h6 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp at h3
  have h7 : y ^ 2 = 1 := by exact_mod_cast h3
  rw [h2, (pow_eq_one_iff_of_nonneg hy.le two_ne_zero).1 h7, ofReal_one]

/-- Up to an exponential factor `Γ_r` is bounded on a vertical strip of width `1`. -/
theorem exists_norm_quantumGamma_le (hr : 2 ≤ r) : ∃ K : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
    ‖(Real.sin (Real.pi / r) : ℂ) ^ (z - 1) * quantumGamma r z‖ ≤ K := by
  have hr' : 1 < r := by linarith
  have hs := sqrt_pos hr'
  have hb : 0 < (√r)⁻¹ := inv_pos.2 hs
  have hsin := sin_pos hr'
  have hY : r / 2 / √r < ((√r)⁻¹ + (√r)⁻¹⁻¹) / 2 := by
    rw [halfWidth_eq hr', div_lt_div_iff_of_pos_right hs]
    linarith
  obtain ⟨K, hK, h1⟩ := exists_bound_faddeevPhi_of_re_nonpos hb hY
  obtain ⟨L, hL, h2⟩ := exists_bound_faddeevPhi_of_re_nonneg hb hY
  refine ⟨√r * 2 * (K + L), fun z h3 h4 => ?_⟩
  have h5 : (Real.sin (Real.pi / r) : ℂ) ^ (z - 1) * quantumGamma r z = √r * 2 ^ (1 - z) *
      (exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) / faddeevPhi (√r)⁻¹ (dilogPoint r z)) *
        faddeevPhi (√r)⁻¹ 0 := by
    have h6 : (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - z) =
        2 ^ (1 - z) * (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) := by
      simpa using mul_cpow_ofReal_nonneg zero_le_two hsin.le (1 - z)
    have h7 : (Real.sin (Real.pi / r) : ℂ) ^ (z - 1) * (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) =
        1 := by
      rw [← cpow_add _ _ (ofReal_ne_zero.2 hsin.ne'), sub_add_sub_cancel, sub_self, cpow_zero]
    rw [quantumGamma_eq, h6]
    linear_combination √r * 2 ^ (1 - z) *
      (exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) / faddeevPhi (√r)⁻¹ (dilogPoint r z)) *
        faddeevPhi (√r)⁻¹ 0 * h7
  have h6 : ‖exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) /
      faddeevPhi (√r)⁻¹ (dilogPoint r z)‖ ≤ K + L := by
    have h7 : ‖exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r))‖ =
        Real.exp (Real.pi * (z.re - (r + 1) / 2) * z.im / r) := by
      rw [norm_exp, show -Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r) =
        ((Real.pi / (2 * r) : ℝ) : ℂ) * (-I * (z - ((r + 1) / 2 : ℝ)) ^ 2) by push_cast; ring,
        re_ofReal_mul]
      congr 1
      simp [sq]
      ring
    have h8 : |(dilogPoint r z).im| ≤ r / 2 / √r := by
      rw [dilogPoint_im, abs_div, abs_of_pos hs, div_le_div_iff_of_pos_right hs, abs_le]
      constructor <;> linarith
    have h9 : (z.re - (r + 1) / 2) ≤ 0 := by linarith
    have h10 : 0 < r := by linarith
    rw [norm_div, h7]
    rcases le_total 0 z.im with h | h
    · have h11 := (h1 _ (by rw [dilogPoint_re, neg_div]; exact neg_nonpos.2 (by positivity)) h8).1
      rw [div_le_iff₀ ((inv_pos.2 hK).trans_le h11)]
      refine (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h9) h) h10.le)).trans ?_
      rw [add_mul]
      have := (inv_le_iff_one_le_mul₀' hK).1 h11
      nlinarith [norm_nonneg (faddeevPhi (√r)⁻¹ (dilogPoint r z))]
    · have h11 := (h2 _ (by rw [dilogPoint_re]; exact div_nonneg (by linarith) hs.le) h8).1
      have h12 : -(2 * Real.pi * (dilogPoint r z).re * (dilogPoint r z).im) =
          2 * (Real.pi * (z.re - (r + 1) / 2) * z.im / r) := by
        rw [dilogPoint_re, dilogPoint_im]
        field_simp
        rw [Real.sq_sqrt h10.le]
      have h13 : 0 ≤ Real.pi * (z.re - (r + 1) / 2) * z.im / r :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h9) h) h10.le
      rw [h12] at h11
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h11)]
      have h14 := (inv_mul_le_iff₀ hL).1 h11
      refine (Real.exp_le_exp.2 (le_mul_of_one_le_left h13 one_le_two)).trans (h14.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h7 : ‖(2 : ℂ) ^ (1 - z)‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (y := (1 - z).re) (z := 1) ?_).trans_eq
      (Real.rpow_one _)
    rw [sub_re, one_re]
    linarith
  have h8 : ‖faddeevPhi (√r)⁻¹ 0‖ = 1 := by simpa using norm_faddeevPhi_real hb 0
  rw [h5, norm_mul, norm_mul, norm_mul, h8, mul_one, norm_real, Real.norm_of_nonneg hs.le]
  gcongr

/-- `Γ_r` is `0` at its poles `0, -1, …` and at its zeros `r + 1, r + 2, …`. -/
theorem quantumGamma_natCast_eq_zero {r : ℕ} (hr : 1 < r) (m : ℕ) :
    quantumGamma r (-m) = 0 ∧ quantumGamma r (r + 1 + m) = 0 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hs := sqrt_pos hr1
  have hb : 0 < (√(r : ℝ))⁻¹ := inv_pos.2 hs
  have h1 : (((m : ℝ) + 1 / 2) * (√r)⁻¹ + ((0 : ℕ) + 1 / 2) / (√r)⁻¹ : ℝ) =
      ((r + 1) / 2 + m) / √r := by
    have h2 := Real.sq_sqrt (one_pos.trans hr1).le
    push_cast
    field_simp
    rw [h2]
    ring
  refine ⟨(quantumGamma_eq_zero_iff hr1).2
      ((FurtherTheory.QuantumDilogarithm.faddeevPhi_eq_zero_iff hb _).2 ⟨m, 0, Or.inr ?_⟩),
    (quantumGamma_eq_zero_iff hr1).2
      ((FurtherTheory.QuantumDilogarithm.faddeevPhi_eq_zero_iff hb _).2 ⟨m, 0, Or.inl ?_⟩)⟩ <;>
  · rw [h1, dilogPoint]
    push_cast
    ring

end Published.Links.QuantumGamma
