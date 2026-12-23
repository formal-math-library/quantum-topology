/-
Definitions and first lemmas: the Clifford torus in angle coordinates.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.IntervalCases

/-!
# The Clifford torus in angle coordinates: definitions and first lemmas

## Main results

* `HeegaardFloer.cliffordPoint_mem_range_lower`, `HeegaardFloer.cliffordPoint_mem_range_upper`:
  the two circles in angle coordinates.
* `HeegaardFloer.cliffordChart`: the angle coordinates as a chart of the torus onto the open unit
  disc, around the crossing point.
* `HeegaardFloer.isPreconnected_cliffordTorus_diff`: the complement of the two circles in the
  torus is connected.
-/

open Set Complex

namespace HeegaardFloer

/-- The point of the unit sphere of `ℂ × ℂ` with the angles `z.re` and `z.im`, on the Clifford
torus. -/
noncomputable def cliffordPoint (z : ℂ) : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  ⟨(exp (z.re * I) / (√2 : ℝ), exp (z.im * I) / (√2 : ℝ)), by
    have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change ‖exp (z.re * I) / (√2 : ℝ)‖ ^ 2 + ‖exp (z.im * I) / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_exp_ofReal_mul_I,
      norm_exp_ofReal_mul_I, div_pow, hc2]
    norm_num⟩

theorem cliffordPoint_fst (z : ℂ) :
    (cliffordPoint z : ℂ × ℂ).1 = exp (z.re * I) / (√2 : ℝ) := rfl

theorem cliffordPoint_snd (z : ℂ) :
    (cliffordPoint z : ℂ × ℂ).2 = exp (z.im * I) / (√2 : ℝ) := rfl

theorem continuous_cliffordPoint : Continuous cliffordPoint := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem norm_cliffordPoint_fst (z : ℂ) : ‖(cliffordPoint z : ℂ × ℂ).1‖ = 1 / √2 := by
  rw [cliffordPoint_fst, norm_div, Complex.norm_real, norm_exp_ofReal_mul_I,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

theorem norm_cliffordPoint_snd (z : ℂ) : ‖(cliffordPoint z : ℂ × ℂ).2‖ = 1 / √2 := by
  rw [cliffordPoint_snd, norm_div, Complex.norm_real, norm_exp_ofReal_mul_I,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

/-- The points `cliffordPoint z` lie on the Clifford torus. -/
theorem cliffordPoint_mem (z : ℂ) :
    cliffordPoint z ∈
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} := by
  constructor
  · change ‖(cliffordPoint z : ℂ × ℂ).1‖ ≤ ‖(cliffordPoint z : ℂ × ℂ).2‖
    rw [norm_cliffordPoint_fst, norm_cliffordPoint_snd]
  · change ‖(cliffordPoint z : ℂ × ℂ).2‖ ≤ ‖(cliffordPoint z : ℂ × ℂ).1‖
    rw [norm_cliffordPoint_fst, norm_cliffordPoint_snd]

/-- Angles that differ by multiples of `2π` give the same point. -/
theorem cliffordPoint_eq_of {z z' : ℂ} (h1 : ∃ k : ℤ, z'.re = z.re + k * (2 * Real.pi))
    (h2 : ∃ l : ℤ, z'.im = z.im + l * (2 * Real.pi)) : cliffordPoint z' = cliffordPoint z := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [cliffordPoint_fst, cliffordPoint_fst, hk]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  · rw [cliffordPoint_snd, cliffordPoint_snd, hl]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨l, by push_cast; ring⟩

/-- The argument of `exp (i x) / √2` is `x`, for `x` in `(-π, π]`. -/
theorem arg_exp_div_sqrt_two {x : ℝ} (hx : x ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (x * I) / (√2 : ℝ)) = x := by
  have hc : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, arg_real_mul _ hc, exp_mul_I,
    arg_cos_add_sin_mul_I hx]

/-- The pair of the arguments of two complex numbers, as one complex number, is continuous off
the negative real axes. -/
theorem continuousOn_arg_add_arg_mul_I :
    ContinuousOn (fun q : ℂ × ℂ => (arg q.1 : ℂ) + (arg q.2 : ℂ) * I) (slitPlane ×ˢ slitPlane) := by
  refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuousOn_const)
  · refine continuous_ofReal.comp_continuousOn fun q hq => ?_
    exact ((continuousAt_arg hq.1).comp continuous_fst.continuousAt).continuousWithinAt
  · refine continuous_ofReal.comp_continuousOn fun q hq => ?_
    exact ((continuousAt_arg hq.2).comp continuous_snd.continuousAt).continuousWithinAt

/-- The angle coordinates around the crossing point of the standard diagram, as a chart of the
Clifford torus: it maps the points with angles `x` and `y`, `x ^ 2 + y ^ 2 < 1`, onto the open
unit disc, and its inverse is `cliffordPoint`. -/
noncomputable def cliffordChart :
    OpenPartialHomeomorph
      ↥({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) ℂ where
  toFun p := (arg ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1 : ℂ) +
    (arg ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2 : ℂ) * I
  invFun z := ⟨cliffordPoint z, cliffordPoint_mem z⟩
  source := {p | (((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1 ∈ slitPlane ∧
    ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2 ∈ slitPlane) ∧
    ‖(arg ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1 : ℂ) +
      (arg ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2 : ℂ) * I‖ < 1}
  target := Metric.ball 0 1
  map_source' p hp := mem_ball_zero_iff.2 hp.2
  map_target' z hz := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hpi := Real.two_le_pi
    have hx : z.re ∈ Ioc (-Real.pi) Real.pi := by
      have := abs_le.1 ((abs_re_le_norm z).trans hz1.le)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hy : z.im ∈ Ioc (-Real.pi) Real.pi := by
      have := abs_le.1 ((abs_im_le_norm z).trans hz1.le)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have h1 : arg (exp (z.re * I) / (√2 : ℝ)) = z.re := arg_exp_div_sqrt_two hx
    have h2 : arg (exp (z.im * I) / (√2 : ℝ)) = z.im := arg_exp_div_sqrt_two hy
    have hne : ∀ x : ℝ, exp (x * I) / (√2 : ℝ) ≠ 0 := fun x =>
      div_ne_zero (exp_ne_zero _) (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change exp (z.re * I) / (√2 : ℝ) ∈ slitPlane
      rw [mem_slitPlane_iff_arg, h1]
      exact ⟨by linarith [hx.2, abs_le.1 ((abs_re_le_norm z).trans hz1.le)], hne _⟩
    · change exp (z.im * I) / (√2 : ℝ) ∈ slitPlane
      rw [mem_slitPlane_iff_arg, h2]
      exact ⟨by linarith [hy.2, abs_le.1 ((abs_im_le_norm z).trans hz1.le)], hne _⟩
    · change ‖(arg (exp (z.re * I) / (√2 : ℝ)) : ℂ) + (arg (exp (z.im * I) / (√2 : ℝ)) : ℂ) * I‖
        < 1
      rw [h1, h2, re_add_im]
      exact hz1
  left_inv' p hp := by
    have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have heq : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ =
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ :=
      le_antisymm p.2.1 p.2.2
    have hsum : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ ^ 2 +
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ^ 2 = 1 := p.1.2
    have hn1 : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ = 1 / √2 := by
      have h3 : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ ^ 2 =
          (1 / √2) ^ 2 := by
        rw [div_pow, hc2]
        rw [← heq] at hsum
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
    have hn2 : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ = 1 / √2 :=
      heq ▸ hn1
    have key : ∀ q : ℂ, ‖q‖ = 1 / √2 → exp (arg q * I) / (√2 : ℝ) = q := by
      intro q hq
      have h2 := norm_mul_exp_arg_mul_I q
      rw [hq] at h2
      rw [div_eq_iff hcne]
      calc exp (arg q * I) = ((1 / √2 : ℝ) : ℂ) * exp (arg q * I) * (√2 : ℝ) := by
            push_cast
            field_simp
        _ = q * (√2 : ℝ) := by rw [h2]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change exp ((_ + _ * I : ℂ).re * I) / (√2 : ℝ) = _
      rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      exact key _ hn1
    · change exp ((_ + _ * I : ℂ).im * I) / (√2 : ℝ) = _
      rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
      exact key _ hn2
  right_inv' z hz := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hpi := Real.two_le_pi
    have hx : z.re ∈ Ioc (-Real.pi) Real.pi := by
      have := abs_le.1 ((abs_re_le_norm z).trans hz1.le)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hy : z.im ∈ Ioc (-Real.pi) Real.pi := by
      have := abs_le.1 ((abs_im_le_norm z).trans hz1.le)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    change (arg (exp (z.re * I) / (√2 : ℝ)) : ℂ) + (arg (exp (z.im * I) / (√2 : ℝ)) : ℂ) * I = z
    rw [arg_exp_div_sqrt_two hx, arg_exp_div_sqrt_two hy, re_add_im]
  open_source :=
    (continuousOn_arg_add_arg_mul_I.norm.isOpen_inter_preimage
      (isOpen_slitPlane.prod isOpen_slitPlane) isOpen_Iio).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  open_target := Metric.isOpen_ball
  continuousOn_toFun :=
    continuousOn_arg_add_arg_mul_I.comp
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn fun _ hp => hp.1
  continuousOn_invFun := (continuous_cliffordPoint.subtype_mk _).continuousOn

theorem cliffordChart_target : cliffordChart.target = Metric.ball 0 1 := rfl

theorem cliffordChart_symm_apply (z : ℂ) :
    ((cliffordChart.symm z :
      ↥({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})) :
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) = cliffordPoint z := rfl

section Circles

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- A multiple of `2π` of absolute value less than `2π` is zero. -/
theorem eq_zero_of_abs_lt_two_pi {x : ℝ} (hx : |x| < 2 * Real.pi) {n : ℤ}
    (hn : x = n * (2 * Real.pi)) : x = 0 := by
  have hpi := Real.pi_pos
  rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hx
  have h1 : |(n : ℝ)| < 1 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff] at h2
  rw [hn, h2]
  simp

/-- In angle coordinates the lower circle `u ↦ (u / √2, 1 / √2)` is the line `z.im = 0`. -/
theorem cliffordPoint_mem_range_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) {z : ℂ}
    (hz : |z.im| < 2 * Real.pi) : cliffordPoint z ∈ range (Function.uncurry α) ↔ z.im = 0 := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  constructor
  · rintro ⟨⟨i, u⟩, hu⟩
    have h1 : (α i u : ℂ × ℂ).2 = (cliffordPoint z : ℂ × ℂ).2 := by
      rw [show α i u = cliffordPoint z from hu]
    rw [hα, cliffordPoint_snd, div_left_inj' hcne, Circle.coe_one, eq_comm, exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine eq_zero_of_abs_lt_two_pi hz (n := n) ?_
    have h2 := congrArg Complex.im hn
    simpa using h2
  · intro h0
    refine ⟨(0, Circle.exp z.re), Subtype.ext ?_⟩
    change (α 0 (Circle.exp z.re) : ℂ × ℂ) = _
    rw [hα]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst, Circle.coe_exp]
    · rw [cliffordPoint_snd, h0]
      simp

/-- In angle coordinates the upper circle `u ↦ (1 / √2, u / √2)` is the line `z.re = 0`. -/
theorem cliffordPoint_mem_range_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {z : ℂ}
    (hz : |z.re| < 2 * Real.pi) : cliffordPoint z ∈ range (Function.uncurry β) ↔ z.re = 0 := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  constructor
  · rintro ⟨⟨j, u⟩, hu⟩
    have h1 : (β j u : ℂ × ℂ).1 = (cliffordPoint z : ℂ × ℂ).1 := by
      rw [show β j u = cliffordPoint z from hu]
    rw [hβ, cliffordPoint_fst, div_left_inj' hcne, Circle.coe_one, eq_comm, exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine eq_zero_of_abs_lt_two_pi hz (n := n) ?_
    have h2 := congrArg Complex.im hn
    simpa using h2
  · intro h0
    refine ⟨(0, Circle.exp z.im), Subtype.ext ?_⟩
    change (β 0 (Circle.exp z.im) : ℂ × ℂ) = _
    rw [hβ]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst, h0]
      simp
    · rw [cliffordPoint_snd, Circle.coe_exp]

/-- Every point of the Clifford torus has angles in the interval `(0, 2π]`. -/
theorem exists_cliffordPoint_eq {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hp : p ∈
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) :
    ∃ z : ℂ, z.re ∈ Ioc 0 (2 * Real.pi) ∧ z.im ∈ Ioc 0 (2 * Real.pi) ∧ cliffordPoint z = p := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have heq : ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ := le_antisymm hp.1 hp.2
  have hsum : ‖(p : ℂ × ℂ).1‖ ^ 2 + ‖(p : ℂ × ℂ).2‖ ^ 2 = 1 := p.2
  have hn1 : ‖(p : ℂ × ℂ).1‖ = 1 / √2 := by
    have h3 : ‖(p : ℂ × ℂ).1‖ ^ 2 = (1 / √2) ^ 2 := by
      rw [div_pow, hc2]
      rw [← heq] at hsum
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
  have hn2 : ‖(p : ℂ × ℂ).2‖ = 1 / √2 := heq ▸ hn1
  -- an angle in `(0, 2π]` for a complex number of norm `1 / √2`
  have key : ∀ q : ℂ, ‖q‖ = 1 / √2 →
      ∃ x : ℝ, x ∈ Ioc 0 (2 * Real.pi) ∧ exp (x * I) / (√2 : ℝ) = q := by
    intro q hq
    have h1 : exp (arg q * I) / (√2 : ℝ) = q := by
      have h2 := norm_mul_exp_arg_mul_I q
      rw [hq] at h2
      rw [div_eq_iff hcne]
      calc exp (arg q * I) = ((1 / √2 : ℝ) : ℂ) * exp (arg q * I) * (√2 : ℝ) := by
            push_cast
            field_simp
        _ = q * (√2 : ℝ) := by rw [h2]
    by_cases h0 : arg q ≤ 0
    · refine ⟨arg q + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg q, Real.pi_pos], by linarith⟩, ?_⟩
      have h2 : exp ((arg q + 2 * Real.pi : ℝ) * I) = exp (arg q * I) := by
        rw [exp_eq_exp_iff_exists_int]
        exact ⟨1, by push_cast; ring⟩
      rw [h2, h1]
    · exact ⟨arg q, ⟨not_le.1 h0, by linarith [arg_le_pi q, Real.pi_pos]⟩, h1⟩
  obtain ⟨x, hx, hx'⟩ := key _ hn1
  obtain ⟨y, hy, hy'⟩ := key _ hn2
  refine ⟨⟨x, y⟩, hx, hy, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [cliffordPoint_fst]
    exact hx'
  · rw [cliffordPoint_snd]
    exact hy'

/-- The complement of the two circles of the standard diagram in the Clifford torus is
connected: it is the image of the open square of the angles in `(0, 2π)`. -/
theorem isPreconnected_cliffordTorus_diff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    IsPreconnected
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry α) ∪ range (Function.uncurry β))) := by
  have hpi := Real.pi_pos
  have hset : ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
      (range (Function.uncurry α) ∪ range (Function.uncurry β)) =
      (fun q : ℝ × ℝ => cliffordPoint ((q.1 : ℂ) + (q.2 : ℂ) * I)) ''
        (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) := by
    ext p
    constructor
    · rintro ⟨hp, hpc⟩
      obtain ⟨z, hx, hy, rfl⟩ := exists_cliffordPoint_eq hp
      refine ⟨(z.re, z.im), ⟨⟨hx.1, lt_of_le_of_ne hx.2 fun h => hpc (Or.inr ?_)⟩,
        ⟨hy.1, lt_of_le_of_ne hy.2 fun h => hpc (Or.inl ?_)⟩⟩, by simp⟩
      · have h' : z.re = 2 * Real.pi := h
        rw [cliffordPoint_eq_of (z := ⟨0, z.im⟩) (z' := z) ⟨1, by simp [h']⟩ ⟨0, by simp⟩]
        exact (cliffordPoint_mem_range_upper hβ (by simp [hpi])).2 rfl
      · have h' : z.im = 2 * Real.pi := h
        rw [cliffordPoint_eq_of (z := ⟨z.re, 0⟩) (z' := z) ⟨0, by simp⟩ ⟨1, by simp [h']⟩]
        exact (cliffordPoint_mem_range_lower hα (by simp [hpi])).2 rfl
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hx' : x ∈ Ioo 0 (2 * Real.pi) := hx
      have hy' : y ∈ Ioo 0 (2 * Real.pi) := hy
      refine ⟨cliffordPoint_mem _, ?_⟩
      rintro (h | h)
      · refine hy'.1.ne' ?_
        simpa using (cliffordPoint_mem_range_lower hα
          (by simpa [abs_of_pos hy'.1] using hy'.2)).1 h
      · refine hx'.1.ne' ?_
        simpa using (cliffordPoint_mem_range_upper hβ
          (by simpa [abs_of_pos hx'.1] using hx'.2)).1 h
  rw [hset]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact continuous_cliffordPoint.comp (by fun_prop)

end Circles

end HeegaardFloer
