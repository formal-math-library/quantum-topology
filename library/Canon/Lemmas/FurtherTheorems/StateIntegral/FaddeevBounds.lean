/-
Faddeev's quantum dilogarithm: holomorphy and bounds from its infinite products.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevInversion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Bounds on the quantum dilogarithm in the plane

For a parameter `b` in the open first quadrant the point `i (s b + r / b)` of the plane has the real
coordinates `s` and `r`.  One infinite product of the quantum dilogarithm depends up to a phase on
`s` alone, and does not vanish for `s > -1/2`; the other on `r`, and does not vanish for `r < 1/2`.
So the quantum dilogarithm and its inverse are bounded in quadrants.

## Main results

* `FurtherTheorems.StateIntegral.infProd_mul_neg`: the inversion relation of the infinite products.
* `FurtherTheorems.StateIntegral.exists_norm_faddeevPhiC_le`,
  `FurtherTheorems.StateIntegral.exists_norm_inv_faddeevPhiC_le`: the bounds.
* `FurtherTheorems.StateIntegral.differentiableAt_faddeevPhiC`: holomorphy outside of the poles.
-/

open Complex Filter Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- The product of the `1 + w q ^ j` is holomorphic in `w`. -/
theorem differentiable_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ fun w => ∏' j : ℕ, (1 + w * q ^ j) := by
  intro w
  have h : MultipliableLocallyUniformlyOn (fun (j : ℕ) (w : ℂ) => 1 + w * q ^ j)
      (Metric.ball 0 (‖w‖ + 1)) := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖w‖ + 1))
      (Eventually.of_forall fun j v hv => ?_) fun _ => by fun_prop
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hv).le (by positivity)
  exact (h.hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
    Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The product of the `1 + w q ^ j` does not vanish in the unit disc. -/
theorem tprod_ne_zero {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    ∏' j : ℕ, (1 + w * q ^ j) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun j h => ?_) ?_
  · have h1 : ‖w * q ^ j‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, norm_pow] at h1
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg w) hw
      (pow_le_one₀ (norm_nonneg q) hq.le)).ne h1
  · simpa using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖w‖

variable {a b s : ℂ}

/-- An infinite product of the quantum dilogarithm in terms of exponentials. -/
theorem infProd_eq_tprod (s a z : ℂ) : infProd s a z = ∏' j : ℕ,
    (1 + exp (2 * π * (a * z) + π * I * (s * a ^ 2)) * exp (2 * π * I * (s * a ^ 2)) ^ j) := by
  refine tprod_congr fun j => ?_
  rw [← exp_nat_mul, ← exp_add]
  ring_nf

/-- The nome of an infinite product. -/
theorem norm_exp_nome (h : 0 < (s * a ^ 2).im) : ‖exp (2 * π * I * (s * a ^ 2))‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff, show 2 * π * I * (s * a ^ 2) =
    ((2 * π : ℝ) : ℂ) * (I * (s * a ^ 2)) by push_cast; ring, re_ofReal_mul, I_mul_re]
  nlinarith [Real.pi_pos]

/-- The argument of an infinite product. -/
theorem norm_exp_argument (s a z : ℂ) : ‖exp (2 * π * (a * z) + π * I * (s * a ^ 2))‖ =
    Real.exp (2 * π * (a * z).re - π * (s * a ^ 2).im) := by
  rw [norm_exp, show 2 * π * (a * z) + π * I * (s * a ^ 2) =
    ((2 * π : ℝ) : ℂ) * (a * z) + (π : ℂ) * (I * (s * a ^ 2)) by push_cast; ring, add_re,
    re_ofReal_mul, re_ofReal_mul, I_mul_re, mul_neg, ← sub_eq_add_neg]

/-- The infinite products are holomorphic. -/
theorem differentiable_infProd (h : 0 < (s * a ^ 2).im) : Differentiable ℂ (infProd s a) := by
  rw [funext (infProd_eq_tprod s a)]
  exact (differentiable_tprod (norm_exp_nome h)).comp
    (f := fun z => exp (2 * π * (a * z) + π * I * (s * a ^ 2))) (by fun_prop)

/-- The infinite products are bounded on half-planes. -/
theorem exists_norm_infProd_le (h : 0 < (s * a ^ 2).im) (c : ℝ) :
    ∃ C : ℝ, ∀ z, (a * z).re ≤ c → ‖infProd s a z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ)
    (Real.exp (2 * π * c - π * (s * a ^ 2).im))).exists_bound_of_continuousOn
    (differentiable_tprod (norm_exp_nome h)).continuous.continuousOn
  refine ⟨C, fun z hz => ?_⟩
  rw [infProd_eq_tprod]
  refine hC _ (mem_closedBall_zero_iff.2 ?_)
  rw [norm_exp_argument]
  gcongr

/-- On smaller half-planes they are bounded away from zero. -/
theorem exists_norm_inv_infProd_le {c : ℝ} (h : 0 < (s * a ^ 2).im) (hc : 2 * c < (s * a ^ 2).im) :
    ∃ C : ℝ, ∀ z, (a * z).re ≤ c → infProd s a z ≠ 0 ∧ ‖(infProd s a z)⁻¹‖ ≤ C := by
  have hr : Real.exp (2 * π * c - π * (s * a ^ 2).im) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hne (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ)
      (Real.exp (2 * π * c - π * (s * a ^ 2).im))) :=
    tprod_ne_zero (norm_exp_nome h) ((mem_closedBall_zero_iff.1 hw).trans_lt hr)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ)
    (Real.exp (2 * π * c - π * (s * a ^ 2).im))).exists_bound_of_continuousOn
    ((differentiable_tprod (norm_exp_nome h)).continuous.continuousOn.inv₀ hne)
  refine ⟨C, fun z hz => ?_⟩
  have hm : exp (2 * π * (a * z) + π * I * (s * a ^ 2)) ∈ Metric.closedBall (0 : ℂ)
      (Real.exp (2 * π * c - π * (s * a ^ 2).im)) := by
    rw [mem_closedBall_zero_iff, norm_exp_argument]
    gcongr
  rw [infProd_eq_tprod]
  exact ⟨hne _ hm, hC _ hm⟩

/-- The exponents of the two nomes have positive imaginary part. -/
theorem im_nome_pos (hb : 0 < b.re) (him : 0 < b.im) :
    0 < (1 * b ^ 2).im ∧ 0 < (-1 * b⁻¹ ^ 2).im := by
  have hn : 0 < normSq b := normSq_pos.2 (Complex.ne_zero_of_re_pos hb)
  have := mul_pos (div_pos hb hn) (div_pos him hn)
  refine ⟨?_, ?_⟩
  · rw [one_mul, sq, mul_im]
    positivity
  · rw [neg_one_mul, neg_im, sq, mul_im, inv_im, inv_re, neg_div]
    linarith

/-- At the poles of the quantum dilogarithm the denominator vanishes. -/
theorem infProd_pole (hb : b ≠ 0) (j k : ℕ) :
    infProd (-1) b⁻¹ (I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹)) = 0 := by
  refine tprod_of_exists_eq_zero ⟨k, ?_⟩
  have : 2 * π * b⁻¹ * (I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹) +
      -1 * (k + 1 / 2) * b⁻¹ * I) = j * (2 * π * I) + π * I := by
    field_simp
    ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I]
  ring

/-- At its zeros the numerator vanishes. -/
theorem infProd_zero (hb : b ≠ 0) (j k : ℕ) :
    infProd 1 b (-(I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹))) = 0 := by
  refine tprod_of_exists_eq_zero ⟨j, ?_⟩
  have : 2 * π * b * (-(I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹)) +
      1 * (j + 1 / 2) * b * I) = -(k * (2 * π * I) + π * I) := by
    field_simp
    ring
  rw [this, exp_neg, exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I]
  norm_num

/-- The point with the coordinates `s`, `r`, in half-planes of which the infinite products are
bounded. -/
theorem re_mul_point (hb : b ≠ 0) (s r : ℝ) :
    (b * (I * (s * b + r * b⁻¹))).re = -s * (1 * b ^ 2).im ∧
      (b⁻¹ * (I * (s * b + r * b⁻¹))).re = r * (-1 * b⁻¹ ^ 2).im := by
  refine ⟨?_, ?_⟩
  · rw [show b * (I * (s * b + r * b⁻¹)) = I * ((s : ℂ) * (1 * b ^ 2) + (r : ℝ)) by field_simp,
      I_mul_re, add_im, im_ofReal_mul, ofReal_im]
    ring
  · rw [show b⁻¹ * (I * (s * b + r * b⁻¹)) = I * ((s : ℝ) - (r : ℂ) * (-1 * b⁻¹ ^ 2)) by
      field_simp; ring, I_mul_re, sub_im, im_ofReal_mul, ofReal_im]
    ring

/-- The quantum dilogarithm where the denominator does not vanish. -/
theorem faddeevPhiC_eq_div (hb : 0 < b.re) (him : 0 < b.im) {z : ℂ}
    (hz : infProd (-1) b⁻¹ z ≠ 0) : faddeevPhiC b z = infProd 1 b z / infProd (-1) b⁻¹ z := by
  rw [eq_div_iff hz]
  refine faddeevPhiC_mul_infProd hb him fun j k h => hz ?_
  rw [h, infProd_pole (Complex.ne_zero_of_re_pos hb)]

/-- Its inverse where the numerator does not vanish. -/
theorem inv_faddeevPhiC_eq_div (hb : 0 < b.re) (him : 0 < b.im) {z : ℂ}
    (hz : infProd 1 b z ≠ 0) : (faddeevPhiC b z)⁻¹ = infProd (-1) b⁻¹ z / infProd 1 b z := by
  have h0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  by_cases h : infProd (-1) b⁻¹ z = 0
  · have hp : ∃ j k : ℕ, z = I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹) := by
      by_contra! h3
      have := faddeevPhiC_mul_infProd hb him h3
      rw [h, mul_zero] at this
      exact hz this.symm
    obtain ⟨j, k, rfl⟩ := hp
    obtain ⟨C, hC⟩ := exists_norm_inv_infProd_le (c := 0) h2 (by simpa using h2)
    have h4 : infProd (-1) b⁻¹ (-(I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹))) ≠ 0 := by
      refine (hC _ ?_).1
      have := (re_mul_point h0 (-(j + 1 / 2)) (-(k + 1 / 2))).2
      push_cast at this
      rw [show -(I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹)) =
        I * (-(j + 1 / 2) * b + -(k + 1 / 2) * b⁻¹) by ring, this]
      have : (0 : ℝ) ≤ (k + 1 / 2) := by positivity
      nlinarith
    rw [h, zero_div, inv_faddeevPhiC hb, faddeevPhiC_eq_div hb him h4, infProd_zero h0, zero_div,
      zero_mul]
  · rw [faddeevPhiC_eq_div hb him h, inv_div]

/-- **The inversion relation of the infinite products.** -/
theorem infProd_mul_neg (hb : 0 < b.re) (him : 0 < b.im) (z : ℂ) :
    infProd 1 b z * infProd 1 b (-z) =
      exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2) *
        (infProd (-1) b⁻¹ z * infProd (-1) b⁻¹ (-z)) := by
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  have d1 := differentiable_infProd h1
  have d2 := differentiable_infProd h2
  refine eq_of_eq_ofReal (f := fun z => infProd 1 b z * infProd 1 b (-z))
    (g := fun z => exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2) *
      (infProd (-1) b⁻¹ z * infProd (-1) b⁻¹ (-z))) (w := |z.im| + 1)
    (fun z _ => by fun_prop) (fun z _ => by fun_prop) (fun x => ?_) (lt_add_one _)
  have h (x : ℝ) : faddeevPhiC b x * infProd (-1) b⁻¹ x = infProd 1 b x := by
    refine faddeevPhiC_mul_infProd hb him fun j k h => ?_
    have := congrArg im h
    have h3 := AndersenKashaev.inv_re_pos hb
    have e1 : ((j : ℂ) + 1 / 2) * b = ((j + 1 / 2 : ℝ) : ℂ) * b := by push_cast; ring
    have e2 : ((k : ℂ) + 1 / 2) * b⁻¹ = ((k + 1 / 2 : ℝ) : ℂ) * b⁻¹ := by push_cast; ring
    rw [ofReal_im, I_mul_im, add_re, e1, e2, re_ofReal_mul, re_ofReal_mul] at this
    have : 0 < (j + 1 / 2 : ℝ) * b.re + (k + 1 / 2 : ℝ) * b⁻¹.re := by positivity
    linarith
  have h' := h (-x)
  push_cast at h'
  rw [← AndersenKashaev.faddeevPhiC_mul_neg hb, ← h, ← h']
  ring

/-- The quantum dilogarithm is bounded below and to the right of its poles. -/
theorem exists_norm_faddeevPhiC_le (hb : 0 < b.re) (him : 0 < b.im) {r₀ : ℝ} (hr : r₀ < 1 / 2)
    (s₀ : ℝ) : ∃ C : ℝ, ∀ s r : ℝ, s₀ ≤ s → r ≤ r₀ →
      ‖faddeevPhiC b (I * (s * b + r * b⁻¹))‖ ≤ C := by
  have h0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  obtain ⟨C, hC⟩ := exists_norm_infProd_le h1 (-s₀ * (1 * b ^ 2).im)
  obtain ⟨D, hD⟩ := exists_norm_inv_infProd_le (c := r₀ * (-1 * b⁻¹ ^ 2).im) h2 (by nlinarith)
  refine ⟨C * D, fun s r hs hr => ?_⟩
  obtain ⟨e1, e2⟩ := re_mul_point h0 s r
  have hc := hC _ (e1.trans_le (by nlinarith))
  obtain ⟨hne, hd⟩ := hD _ (e2.trans_le (by nlinarith))
  rw [faddeevPhiC_eq_div hb him hne, div_eq_mul_inv, norm_mul]
  exact mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)

/-- Its inverse is bounded away from its zeros. -/
theorem exists_norm_inv_faddeevPhiC_le (hb : 0 < b.re) (him : 0 < b.im) {s₀ : ℝ}
    (hs : -(1 / 2) < s₀) (r₀ : ℝ) : ∃ C : ℝ, ∀ s r : ℝ, s₀ ≤ s → r ≤ r₀ →
      ‖(faddeevPhiC b (I * (s * b + r * b⁻¹)))⁻¹‖ ≤ C := by
  have h0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  obtain ⟨C, hC⟩ := exists_norm_infProd_le h2 (r₀ * (-1 * b⁻¹ ^ 2).im)
  obtain ⟨D, hD⟩ := exists_norm_inv_infProd_le (c := -s₀ * (1 * b ^ 2).im) h1 (by nlinarith)
  refine ⟨C * D, fun s r hs hr => ?_⟩
  obtain ⟨e1, e2⟩ := re_mul_point h0 s r
  have hc := hC _ (e2.trans_le (by nlinarith))
  obtain ⟨hne, hd⟩ := hD _ (e1.trans_le (by nlinarith))
  rw [inv_faddeevPhiC_eq_div hb him hne, div_eq_mul_inv, norm_mul]
  exact mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)

/-- The quantum dilogarithm is holomorphic at every point which is not a pole. -/
theorem differentiableAt_faddeevPhiC (hb : 0 < b.re) (him : 0 < b.im) {s r : ℝ}
    (h : s < 1 / 2 ∨ r < 1 / 2) :
    DifferentiableAt ℂ (faddeevPhiC b) (I * (s * b + r * b⁻¹)) := by
  have h0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  have d1 := differentiable_infProd h1
  have d2 := differentiable_infProd h2
  rcases h with h | h
  · obtain ⟨C, hC⟩ := exists_norm_inv_infProd_le (c := s * (1 * b ^ 2).im) h1 (by nlinarith)
    have hne : infProd 1 b (-(I * (s * b + r * b⁻¹))) ≠ 0 := by
      refine (hC _ (le_of_eq ?_)).1
      have := (re_mul_point h0 (-s) (-r)).1
      push_cast at this
      rw [show -(I * (s * b + r * b⁻¹)) = I * (-s * b + -r * b⁻¹) by ring, this, neg_neg]
    have hd : DifferentiableAt ℂ (fun z => infProd (-1) b⁻¹ (-z) / infProd 1 b (-z) *
        (exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2)))
        (I * (s * b + r * b⁻¹)) := by
      fun_prop (disch := exact hne)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(d1.comp differentiable_neg).continuous.continuousAt.eventually_ne hne]
      with z hz
    rw [← inv_faddeevPhiC_eq_div hb him hz, inv_faddeevPhiC hb, neg_neg, neg_sq]
    exact (inv_mul_cancel_right₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) _).symm
  · obtain ⟨C, hC⟩ := exists_norm_inv_infProd_le (c := r * (-1 * b⁻¹ ^ 2).im) h2 (by nlinarith)
    have hne := (hC _ (re_mul_point h0 s r).2.le).1
    refine (d1.differentiableAt.div d2.differentiableAt hne).congr_of_eventuallyEq ?_
    filter_upwards [d2.continuous.continuousAt.eventually_ne hne] with z hz
    exact faddeevPhiC_eq_div hb him hz

end FurtherTheorems.StateIntegral
