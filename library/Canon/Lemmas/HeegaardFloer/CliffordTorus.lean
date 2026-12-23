/-
The Clifford torus in angle coordinates: a chart around the crossing of the standard diagram of
genus one of the three-sphere, the complement of its two circles, and the diagram with three
crossings obtained from the standard one by a finger move.
-/
import Canon.Lemmas.HeegaardFloer.Codes
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# The Clifford torus in angle coordinates

The Clifford torus of the unit sphere of `ℂ × ℂ` consists of the points `p` with
`‖p.1‖ = ‖p.2‖`. It is parametrised by two angles: `HeegaardFloer.cliffordPoint z` is the point
`(exp (i z.re) / √2, exp (i z.im) / √2)`.

The standard Heegaard diagram of genus one of the three-sphere lives on this torus: the lower
circle `u ↦ (u / √2, 1 / √2)` is the line `z.im = 0`, the upper circle `u ↦ (1 / √2, u / √2)`
is the line `z.re = 0`, and they cross once, at the point of `z = 0`.

## Main results

* `HeegaardFloer.cliffordPoint_mem_range_lower`, `HeegaardFloer.cliffordPoint_mem_range_upper`:
  the two circles in angle coordinates.
* `HeegaardFloer.cliffordChart`: the angle coordinates as a chart of the torus onto the open unit
  disc, around the crossing point.
* `HeegaardFloer.isPreconnected_cliffordTorus_diff`: the complement of the two circles in the
  torus is connected.

## The finger diagram

A second diagram of the three-sphere lives on the same torus. With `f` a piecewise linear
profile that vanishes outside a short interval (`HeegaardFloer.fingerAngle`), its lower circle is
the graph `z.im = f z.re` and its upper circle is the graph `z.re = f z.im`. Each of them is the
image of a standard circle under a homeomorphism of the sphere that keeps the two solid tori
(`HeegaardFloer.fingerTwist`, `HeegaardFloer.fingerTwistUpper`). The two circles cross at the
three points of angles `(-1/2, 1/2)`, `(0, 0)`, `(1/2, -1/2)`, and they cut the torus into two
bigons and an octagon.

* `HeegaardFloer.onFinger_and_onFinger_iff_exists`: the three crossing points.
* `HeegaardFloer.fingerFrame`, `HeegaardFloer.onFinger_fingerFrame_iff`: affine frames at the
  crossings in which the lower circle is the real axis and the upper circle is the imaginary
  axis.
* `HeegaardFloer.fingerBigon_region`, `HeegaardFloer.fingerBig_image_subset_connectedComponentIn`,
  `HeegaardFloer.mem_fingerBig_image_or_bigon`: the two bigons are regions of the torus and open
  discs, and every other point off the circles lies in the region of the basepoint.
* `HeegaardFloer.exists_isFrameArc`: the twelve ends at the crossings are joined in pairs by
  arcs of the circles, as in the code `HeegaardFloer.fingerEdge`, and every arc has push-off
  curves that join the two corners on its left.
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

/-- A power of `i` is a Gaussian integer. -/
theorem exists_int_I_pow (n : ℕ) : ∃ k l : ℤ, (I ^ n).re = k ∧ (I ^ n).im = l := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, l, hk, hl⟩ := ih
    exact ⟨-l, k, by simp [pow_succ, hl], by simp [pow_succ, hk]⟩

/-- A full turn in one of the four directions `1`, `i`, `-1`, `-i` does not move the point. -/
theorem cliffordPoint_add_two_pi_mul_I_pow (z : ℂ) (n : ℕ) :
    cliffordPoint (z + (2 * Real.pi : ℝ) * I ^ n) = cliffordPoint z := by
  obtain ⟨k, l, hk, hl⟩ := exists_int_I_pow n
  refine cliffordPoint_eq_of ⟨k, ?_⟩ ⟨l, ?_⟩
  · rw [add_re, re_ofReal_mul, hk]
    ring
  · rw [add_im, im_ofReal_mul, hl]
    ring

/-- Multiplication by a power of `i` keeps or exchanges the absolute values of the real and of
the imaginary part. -/
theorem abs_re_im_mul_I_pow (z : ℂ) (n : ℕ) :
    (|(z * I ^ n).re| = |z.re| ∧ |(z * I ^ n).im| = |z.im|) ∨
      (|(z * I ^ n).re| = |z.im| ∧ |(z * I ^ n).im| = |z.re|) := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    have h1 : (z * I ^ (n + 1)).re = -(z * I ^ n).im := by
      rw [pow_succ, ← mul_assoc, mul_I_re]
    have h2 : (z * I ^ (n + 1)).im = (z * I ^ n).re := by
      rw [pow_succ, ← mul_assoc, mul_I_im]
    rw [h1, h2, abs_neg]
    rcases ih with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr ⟨h4, h3⟩
    · exact Or.inl ⟨h4, h3⟩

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

/-- A complex number in an open quarter of the plane between two of the directions `1`, `i`,
`-1`, `-i` lies on neither axis. -/
theorem re_ne_zero_and_im_ne_zero_of_quarter {z : ℂ} {n : ℕ} (hre : 0 < (z * (-I) ^ n).re)
    (him : 0 < (z * (-I) ^ n).im) : z.re ≠ 0 ∧ z.im ≠ 0 := by
  have h1 : z * (-I) ^ n * I ^ n = z := by
    rw [mul_assoc, ← mul_pow]
    simp
  have h2 := abs_re_im_mul_I_pow (z * (-I) ^ n) n
  rw [h1, abs_of_pos hre, abs_of_pos him] at h2
  constructor
  · intro h
    rw [h, abs_zero] at h2
    rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  · intro h
    rw [h, abs_zero] at h2
    rcases h2 with ⟨-, h3⟩ | ⟨-, h3⟩ <;> linarith

/-- A positive multiple of `i ^ j` is real exactly when `j` is even. -/
theorem im_ofReal_mul_I_pow_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (j : ZMod 4) :
    ((r : ℂ) * I ^ j.val).im = 0 ↔ j.val % 2 = 0 := by
  have h : ∀ n : ℕ, n < 4 → (((r : ℂ) * I ^ n).im = 0 ↔ n % 2 = 0) := by
    intro n hn
    interval_cases n <;> simp [hr, pow_succ]
  exact h _ (ZMod.val_lt j)

/-- A positive multiple of `i ^ j` is imaginary exactly when `j` is odd. -/
theorem re_ofReal_mul_I_pow_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (j : ZMod 4) :
    ((r : ℂ) * I ^ j.val).re = 0 ↔ j.val % 2 = 1 := by
  have h : ∀ n : ℕ, n < 4 → (((r : ℂ) * I ^ n).re = 0 ↔ n % 2 = 1) := by
    intro n hn
    interval_cases n <;> simp [hr, pow_succ]
  exact h _ (ZMod.val_lt j)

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

/-- A point of angle coordinates in an open quarter of the unit disc lies off both circles. The
quarter `j` consists of the `z` of norm less than one for which `z * (-i) ^ j` has positive real
and imaginary part. -/
theorem cliffordPoint_notMem_of_quarter
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {z : ℂ} {n : ℕ}
    (hz : ‖z‖ < 1) (hre : 0 < (z * (-I) ^ n).re) (him : 0 < (z * (-I) ^ n).im) :
    cliffordPoint z ∉ range (Function.uncurry α) ∪ range (Function.uncurry β) := by
  have hpi := Real.two_le_pi
  have hx : |z.re| < 2 * Real.pi := by linarith [abs_re_le_norm z]
  have hy : |z.im| < 2 * Real.pi := by linarith [abs_im_le_norm z]
  have h0 := re_ne_zero_and_im_ne_zero_of_quarter hre him
  rintro (h | h)
  · exact h0.2 ((cliffordPoint_mem_range_lower hα hy).1 h)
  · exact h0.1 ((cliffordPoint_mem_range_upper hβ hx).1 h)

end Circles

/-! ### The arcs of the two circles, pushed off to one side -/

/-- The exponent of a power of a fourth root of unity may be read in `ZMod 4`. -/
theorem pow_val_add_of_pow_four {ω : ℂ} (hω : ω ^ 4 = 1) (j k : ZMod 4) :
    ω ^ (j + k).val = ω ^ j.val * ω ^ k.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hω, pow_add]

/-- The arc that leaves the crossing point of the standard diagram in the direction `i ^ j` and
comes back to it after a full turn (`s = 0`), and its push-off curves to the left (`0 < s`). -/
noncomputable def cliffordArc (j : ZMod 4) (t s : ℝ) :
    {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  cliffordPoint ((((2 * Real.pi * t + s / 3 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) *
    I ^ j.val)

theorem continuous_cliffordArc (j : ZMod 4) : Continuous (Function.uncurry (cliffordArc j)) := by
  refine continuous_cliffordPoint.comp ?_
  fun_prop

theorem cliffordArc_zero_zero (j : ZMod 4) : cliffordArc j 0 0 = cliffordPoint 0 := by
  simp [cliffordArc]

theorem cliffordArc_one_zero (j : ZMod 4) : cliffordArc j 1 0 = cliffordPoint 0 := by
  have h := cliffordPoint_add_two_pi_mul_I_pow 0 j.val
  rw [zero_add] at h
  rw [← h, cliffordArc]
  congr 1
  push_cast
  ring

/-- Near its start the arc is the radius of direction `i ^ j` of the chart. -/
theorem cliffordArc_eq_of_lt (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 8)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, cliffordArc j t 0 = cliffordPoint (r * I ^ j.val) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine ⟨2 * Real.pi * t, ⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩, ?_⟩
  rw [cliffordArc]
  congr 1
  push_cast
  ring

/-- Near its end the arc is the radius of direction `i ^ (j + 2)` of the chart. -/
theorem cliffordArc_eq_of_gt (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (1 - 1 / 8 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, cliffordArc j t 0 = cliffordPoint (r * I ^ (j + 2).val) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine ⟨2 * Real.pi * (1 - t), ⟨by have := ht.2; exact mul_pos (by positivity) (by linarith),
    by nlinarith [ht.1, ht.2]⟩, ?_⟩
  have h2 : I ^ (j + 2).val = -I ^ j.val := by
    rw [pow_val_add_of_pow_four I_pow_four, show (2 : ZMod 4).val = 2 from rfl, I_sq]
    ring
  rw [h2, ← cliffordPoint_add_two_pi_mul_I_pow _ j.val, cliffordArc]
  congr 1
  push_cast
  ring

/-- A push-off curve starts in the quarter `j` of the chart. -/
theorem cliffordArc_zero (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ j.val).re ∧ 0 < (z * (-I) ^ j.val).im) ∧
      cliffordPoint z = cliffordArc j 0 s := by
  have h1 : (((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val * (-I) ^ j.val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [mul_assoc, ← mul_pow]
    simp
  refine ⟨(((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [cliffordArc]
    congr 1
    push_cast
    ring

/-- A push-off curve ends in the quarter `j + 1` of the chart. -/
theorem cliffordArc_one (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ (j + 1).val).re ∧ 0 < (z * (-I) ^ (j + 1).val).im) ∧
      cliffordPoint z = cliffordArc j 1 s := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have h1 : ((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val * (-I) ^ (j + 1).val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [pow_val_add_of_pow_four h4, show (1 : ZMod 4).val = 1 from rfl, pow_one,
      mul_assoc, ← mul_assoc (I ^ j.val), ← mul_pow]
    simp only [mul_neg, I_mul_I, neg_neg, one_pow, one_mul]
    ring_nf
    rw [I_sq]
    ring
  refine ⟨((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [← cliffordPoint_add_two_pi_mul_I_pow _ j.val, cliffordArc]
    congr 1
    push_cast
    ring

section Circles

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- Between its ends the arc runs on exactly one of the two circles. -/
theorem cliffordArc_mem_range
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) (j : ZMod 4)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cliffordArc j t 0 ∈ range (Function.uncurry α) ∪ range (Function.uncurry β) ∧
      ¬ (cliffordArc j t 0 ∈ range (Function.uncurry α) ∧
        cliffordArc j t 0 ∈ range (Function.uncurry β)) := by
  have hpi := Real.pi_pos
  have h0 : 0 < 2 * Real.pi * t := by have := ht.1; positivity
  have h1 : 2 * Real.pi * t < 2 * Real.pi := by nlinarith [ht.2]
  have he : cliffordArc j t 0 = cliffordPoint (((2 * Real.pi * t : ℝ) : ℂ) * I ^ j.val) := by
    rw [cliffordArc]
    congr 1
    push_cast
    ring
  rw [he]
  have h2 := abs_re_im_mul_I_pow ((2 * Real.pi * t : ℝ) : ℂ) j.val
  rw [ofReal_re, ofReal_im, abs_zero, abs_of_pos h0] at h2
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 := cliffordPoint_mem_range_lower hα (z := ((2 * Real.pi * t : ℝ) : ℂ) * I ^ j.val)
      (by rw [h4]; positivity)
    have h6 := cliffordPoint_mem_range_upper hβ (z := ((2 * Real.pi * t : ℝ) : ℂ) * I ^ j.val)
      (by rw [h3]; exact h1)
    refine ⟨Or.inl (h5.2 (abs_eq_zero.1 h4)), fun h => ?_⟩
    have h7 := h6.1 h.2
    rw [h7, abs_zero] at h3
    linarith
  · have h5 := cliffordPoint_mem_range_lower hα (z := ((2 * Real.pi * t : ℝ) : ℂ) * I ^ j.val)
      (by rw [h4]; exact h1)
    have h6 := cliffordPoint_mem_range_upper hβ (z := ((2 * Real.pi * t : ℝ) : ℂ) * I ^ j.val)
      (by rw [h3]; positivity)
    refine ⟨Or.inr (h6.2 (abs_eq_zero.1 h3)), fun h => ?_⟩
    have h7 := h5.1 h.1
    rw [h7, abs_zero] at h4
    linarith

/-- The push-off curves run off the two circles. -/
theorem cliffordArc_notMem_range
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) (j : ZMod 4)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    cliffordArc j t s ∉ range (Function.uncurry α) ∪ range (Function.uncurry β) := by
  have hpi := Real.two_le_pi
  have hA0 : 0 < 2 * Real.pi * t + s / 3 * (1 - 2 * t) := by
    nlinarith [ht.1, ht.2, hs.1, hs.2, mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ 2 * Real.pi - 2)]
  have hA1 : 2 * Real.pi * t + s / 3 * (1 - 2 * t) < 2 * Real.pi := by
    nlinarith [ht.1, ht.2, hs.1, hs.2,
      mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) (by linarith : (0 : ℝ) ≤ 2 * Real.pi - 2)]
  have hB0 : 0 < s / 3 := by linarith [hs.1]
  have hB1 : s / 3 < 2 * Real.pi := by linarith [hs.2]
  have h2 := abs_re_im_mul_I_pow
    (((2 * Real.pi * t + s / 3 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) j.val
  rw [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
    mul_one, add_zero, zero_add, abs_of_pos hA0, abs_of_pos hB0] at h2
  rw [cliffordArc]
  rintro (h | h)
  · rcases h2 with ⟨-, h4⟩ | ⟨-, h4⟩
    · have h5 := (cliffordPoint_mem_range_lower hα (by rw [h4]; exact hB1)).1 h
      rw [h5, abs_zero] at h4
      linarith
    · have h5 := (cliffordPoint_mem_range_lower hα (by rw [h4]; exact hA1)).1 h
      rw [h5, abs_zero] at h4
      linarith
  · rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    · have h5 := (cliffordPoint_mem_range_upper hβ (by rw [h3]; exact hA1)).1 h
      rw [h5, abs_zero] at h3
      linarith
    · have h5 := (cliffordPoint_mem_range_upper hβ (by rw [h3]; exact hB1)).1 h
      rw [h5, abs_zero] at h3
      linarith

end Circles

/-! ### The profile of the finger -/

theorem max_min_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : max a (min b x) = a := by
  rw [min_eq_right (hx.trans hab), max_eq_left hx]

theorem max_min_of_mem {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : max a (min b x) = x := by
  rw [min_eq_right h2, max_eq_right h1]

theorem max_min_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : max a (min b x) = b := by
  rw [min_eq_left hx, max_eq_right hab]

/-- Cutting off at two levels does not increase distances and keeps the order. -/
theorem max_min_sub_max_min {a b x y : ℝ} (hxy : x ≤ y) :
    0 ≤ max a (min b y) - max a (min b x) ∧ max a (min b y) - max a (min b x) ≤ y - x := by
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- The profile of the finger: an odd piecewise linear function which is `-2 x` on
`[-1/4, 1/4]`, equal to `-1/2` on `[1/4, 1]`, and zero outside `[-3/2, 3/2]`. -/
noncomputable def fingerBump (x : ℝ) : ℝ :=
  -max (-(1 / 2)) (min (1 / 2) (2 * x)) + max 0 (min (1 / 2) (x - 1)) +
    max (-(1 / 2)) (min 0 (x + 1))

/-- The seven pieces of the profile. -/
theorem fingerBump_cases (x : ℝ) :
    (x ≤ -(3 / 2) ∧ fingerBump x = 0) ∨ (-(3 / 2) ≤ x ∧ x ≤ -1 ∧ fingerBump x = x + 3 / 2) ∨
      (-1 ≤ x ∧ x ≤ -(1 / 4) ∧ fingerBump x = 1 / 2) ∨
      (-(1 / 4) ≤ x ∧ x ≤ 1 / 4 ∧ fingerBump x = -(2 * x)) ∨
      (1 / 4 ≤ x ∧ x ≤ 1 ∧ fingerBump x = -(1 / 2)) ∨
      (1 ≤ x ∧ x ≤ 3 / 2 ∧ fingerBump x = x - 3 / 2) ∨ (3 / 2 ≤ x ∧ fingerBump x = 0) := by
  unfold fingerBump
  rcases le_total x (-(3 / 2)) with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    rw [max_min_of_le (by norm_num) (by linarith), max_min_of_le (by norm_num) (by linarith),
      max_min_of_le (by norm_num) (by linarith)]
    norm_num
  rcases le_total x (-1) with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    rw [max_min_of_le (by norm_num) (by linarith), max_min_of_le (by norm_num) (by linarith),
      max_min_of_mem (by linarith) (by linarith)]
    ring
  rcases le_total x (-(1 / 4)) with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_⟩))
    rw [max_min_of_le (by norm_num) (by linarith), max_min_of_le (by norm_num) (by linarith),
      max_min_of_ge (by norm_num) (by linarith)]
    norm_num
  rcases le_total x (1 / 4) with h4 | h4
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, ?_⟩)))
    rw [max_min_of_mem (by linarith) (by linarith), max_min_of_le (by norm_num) (by linarith),
      max_min_of_ge (by norm_num) (by linarith)]
    ring
  rcases le_total x 1 with h5 | h5
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5, ?_⟩))))
    rw [max_min_of_ge (by norm_num) (by linarith), max_min_of_le (by norm_num) (by linarith),
      max_min_of_ge (by norm_num) (by linarith)]
    norm_num
  rcases le_total x (3 / 2) with h6 | h6
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h6, ?_⟩)))))
    rw [max_min_of_ge (by norm_num) (by linarith), max_min_of_mem (by linarith) (by linarith),
      max_min_of_ge (by norm_num) (by linarith)]
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6, ?_⟩)))))
    rw [max_min_of_ge (by norm_num) (by linarith), max_min_of_ge (by norm_num) (by linarith),
      max_min_of_ge (by norm_num) (by linarith)]
    norm_num

theorem fingerBump_neg (x : ℝ) : fingerBump (-x) = -fingerBump x := by
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;>
    rcases fingerBump_cases (-x) with h' | h' | h' | h' | h' | h' | h' <;> linarith

theorem abs_fingerBump_le (x : ℝ) : |fingerBump x| ≤ 1 / 2 := by
  rw [abs_le]
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> constructor <;> linarith

theorem fingerBump_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 4) : fingerBump x = -(2 * x) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem fingerBump_of_le {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 1) : fingerBump x = -(1 / 2) := by
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem fingerBump_of_ge {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ -(1 / 4)) : fingerBump x = 1 / 2 := by
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem fingerBump_eq_zero {x : ℝ} (hx : 3 / 2 ≤ |x|) : fingerBump x = 0 := by
  rcases le_abs.1 hx with h' | h' <;>
    rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem fingerBump_nonpos {x : ℝ} (hx : 0 ≤ x) : fingerBump x ≤ 0 := by
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem fingerBump_nonneg {x : ℝ} (hx : x ≤ 0) : 0 ≤ fingerBump x := by
  rcases fingerBump_cases x with h | h | h | h | h | h | h <;> linarith

theorem abs_fingerBump_sub_le (x y : ℝ) : |fingerBump x - fingerBump y| ≤ 2 * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  have h1 := max_min_sub_max_min (a := -(1 / 2)) (b := 1 / 2) (x := 2 * x) (y := 2 * y)
    (by linarith)
  have h2 := max_min_sub_max_min (a := 0) (b := 1 / 2) (x := x - 1) (y := y - 1) (by linarith)
  have h3 := max_min_sub_max_min (a := -(1 / 2)) (b := 0) (x := x + 1) (y := y + 1)
    (by linarith)
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
  unfold fingerBump
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem continuous_fingerBump : Continuous fingerBump := by
  unfold fingerBump
  fun_prop

/-! ### The finger in angle coordinates -/

/-- The profile of the finger, as a function of period `2π`. -/
noncomputable def fingerAngle (x : ℝ) : ℝ := fingerBump (toIocMod Real.two_pi_pos (-Real.pi) x)

theorem fingerAngle_add_int_mul (x : ℝ) (n : ℤ) :
    fingerAngle (x + n * (2 * Real.pi)) = fingerAngle x := by
  unfold fingerAngle
  rw [← zsmul_eq_mul, toIocMod_add_zsmul]

theorem fingerAngle_add_two_pi (x : ℝ) : fingerAngle (x + 2 * Real.pi) = fingerAngle x := by
  have h := fingerAngle_add_int_mul x 1
  rwa [Int.cast_one, one_mul] at h

theorem fingerAngle_sub_two_pi (x : ℝ) : fingerAngle (x - 2 * Real.pi) = fingerAngle x := by
  have h := fingerAngle_add_two_pi (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

theorem fingerAngle_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi) : fingerAngle x = fingerBump x := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold fingerAngle
  rcases h1.eq_or_lt with h | h
  · rw [← h, toIocMod_apply_left, fingerBump_eq_zero, fingerBump_eq_zero]
    · rw [abs_neg, abs_of_pos Real.pi_pos]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  · rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨h, by linarith⟩]

/-- Every real number is an angle in `[-π, π]` up to a multiple of `2π`. -/
theorem exists_abs_le_pi_add_int_mul (x : ℝ) :
    ∃ (y : ℝ) (n : ℤ), |y| ≤ Real.pi ∧ x = y + n * (2 * Real.pi) := by
  refine ⟨toIocMod Real.two_pi_pos (-Real.pi) x, toIocDiv Real.two_pi_pos (-Real.pi) x, ?_, ?_⟩
  · have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x
    rw [abs_le]
    exact ⟨h.1.le, by linarith [h.2]⟩
  · rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]

theorem fingerAngle_neg (x : ℝ) : fingerAngle (-x) = -fingerAngle x := by
  obtain ⟨y, n, hy, rfl⟩ := exists_abs_le_pi_add_int_mul x
  have h : -(y + n * (2 * Real.pi)) = -y + (-n : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, fingerAngle_add_int_mul, fingerAngle_add_int_mul,
    fingerAngle_of_abs_le (by rwa [abs_neg]), fingerAngle_of_abs_le hy, fingerBump_neg]

theorem abs_fingerAngle_le (x : ℝ) : |fingerAngle x| ≤ 1 / 2 := abs_fingerBump_le _

theorem fingerAngle_of_abs_le_quarter {x : ℝ} (hx : |x| ≤ 1 / 4) : fingerAngle x = -(2 * x) := by
  have hpi := Real.pi_gt_three
  rw [fingerAngle_of_abs_le (by linarith), fingerBump_of_abs_le hx]

theorem fingerAngle_of_le {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 1) : fingerAngle x = -(1 / 2) := by
  have hpi := Real.pi_gt_three
  rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), fingerBump_of_le h1 h2]

theorem fingerAngle_of_ge {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ -(1 / 4)) : fingerAngle x = 1 / 2 := by
  have hpi := Real.pi_gt_three
  rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), fingerBump_of_ge h1 h2]

theorem abs_fingerAngle_sub_le (x y : ℝ) : |fingerAngle x - fingerAngle y| ≤ 2 * |x - y| := by
  have hpi := Real.pi_gt_three
  obtain ⟨x', n, hx', rfl⟩ := exists_abs_le_pi_add_int_mul x
  have hy : y = (y - n * (2 * Real.pi)) + n * (2 * Real.pi) := by ring
  have hxy : x' + n * (2 * Real.pi) - y = x' - (y - n * (2 * Real.pi)) := by ring
  rw [hxy]
  nth_rewrite 1 [hy]
  rw [fingerAngle_add_int_mul, fingerAngle_add_int_mul]
  generalize y - n * (2 * Real.pi) = y'
  rcases le_or_gt (1 / 2) |x' - y'| with h | h
  · have h1 := abs_fingerAngle_le x'
    have h2 := abs_fingerAngle_le y'
    calc |fingerAngle x' - fingerAngle y'| ≤ |fingerAngle x'| + |fingerAngle y'| := abs_sub _ _
      _ ≤ 2 * |x' - y'| := by linarith
  · obtain ⟨h3, h4⟩ := abs_lt.1 h
    obtain ⟨h5, h6⟩ := abs_le.1 hx'
    rw [fingerAngle_of_abs_le hx']
    by_cases hy' : |y'| ≤ Real.pi
    · rw [fingerAngle_of_abs_le hy']
      exact abs_fingerBump_sub_le _ _
    · rw [not_le, lt_abs] at hy'
      have e1 : fingerBump x' = 0 := by
        refine fingerBump_eq_zero (le_abs.2 ?_)
        rcases hy' with hy' | hy'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have e2 : fingerAngle y' = 0 := by
        rcases hy' with hy' | hy'
        · rw [← fingerAngle_sub_two_pi, fingerAngle_of_abs_le
            (abs_le.2 ⟨by linarith, by linarith⟩)]
          exact fingerBump_eq_zero (le_abs.2 (Or.inr (by linarith)))
        · rw [← fingerAngle_add_two_pi, fingerAngle_of_abs_le
            (abs_le.2 ⟨by linarith, by linarith⟩)]
          exact fingerBump_eq_zero (le_abs.2 (Or.inl (by linarith)))
      rw [e1, e2, sub_zero, abs_zero]
      positivity

theorem continuous_fingerAngle : Continuous fingerAngle :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact_mod_cast abs_fingerAngle_sub_le x y).continuous

/-- In angle coordinates, the point with the angles `x` and `y` lies on the lower circle of the
finger diagram, the graph of the profile. It lies on the upper circle when this holds with `x`
and `y` exchanged. -/
def OnFinger (x y : ℝ) : Prop := ∃ n : ℤ, y = fingerAngle x + n * (2 * Real.pi)

theorem onFinger_self (x : ℝ) : OnFinger x (fingerAngle x) := ⟨0, by simp⟩

theorem onFinger_add_iff (x y : ℝ) (m n : ℤ) :
    OnFinger (x + m * (2 * Real.pi)) (y + n * (2 * Real.pi)) ↔ OnFinger x y := by
  unfold OnFinger
  rw [fingerAngle_add_int_mul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - n, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + n, by push_cast; linarith⟩

theorem onFinger_neg_iff (x y : ℝ) : OnFinger (-x) (-y) ↔ OnFinger x y := by
  unfold OnFinger
  rw [fingerAngle_neg]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

theorem onFinger_iff_of_abs_lt {x y : ℝ} (h : |y - fingerAngle x| < 2 * Real.pi) :
    OnFinger x y ↔ y = fingerAngle x := by
  constructor
  · rintro ⟨n, hn⟩
    have h0 := eq_zero_of_abs_lt_two_pi h (n := n) (by linarith)
    linarith
  · intro h'
    exact ⟨0, by simp [h']⟩

theorem not_onFinger_of_lt {x y : ℝ} (h1 : fingerAngle x < y)
    (h2 : y < fingerAngle x + 2 * Real.pi) : ¬ OnFinger x y := by
  rintro ⟨n, hn⟩
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < n := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  have h4 : (n : ℝ) < 1 := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

theorem not_onFinger_of_mem_Ioo {x y : ℝ} (h1 : 1 / 2 < y) (h2 : y < 2 * Real.pi - 1 / 2) :
    ¬ OnFinger x y :=
  not_onFinger_of_lt (by linarith [(abs_le.1 (abs_fingerAngle_le x)).2])
    (by linarith [(abs_le.1 (abs_fingerAngle_le x)).1])

/-- A point pushed off the lower circle, more up or down than sideways, is off the lower
circle. -/
theorem not_onFinger_add {x ξ η : ℝ} (h1 : 2 * |ξ| < |η|) (h2 : |η| ≤ 1) :
    ¬ OnFinger (x + ξ) (fingerAngle x + η) := by
  have hpi := Real.pi_gt_three
  have h3 := abs_fingerAngle_sub_le x (x + ξ)
  rw [sub_add_cancel_left, abs_neg] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rw [onFinger_iff_of_abs_lt]
  · intro h
    rw [← h, sub_add_cancel_left, abs_neg] at h3
    linarith
  · rw [abs_lt]
    obtain ⟨h6, h7⟩ := abs_le.1 h2
    have h8 := neg_abs_le η
    have h9 := le_abs_self η
    constructor <;> linarith

/-- The angles `x` and `y` are those of a point off both circles of the finger diagram. -/
def FingerOff (x y : ℝ) : Prop := ¬ OnFinger x y ∧ ¬ OnFinger y x

theorem fingerOff_comm {x y : ℝ} : FingerOff x y ↔ FingerOff y x := and_comm

theorem fingerOff_add_iff (x y : ℝ) (m n : ℤ) :
    FingerOff (x + m * (2 * Real.pi)) (y + n * (2 * Real.pi)) ↔ FingerOff x y := by
  unfold FingerOff
  rw [onFinger_add_iff, onFinger_add_iff]

theorem fingerOff_neg_iff (x y : ℝ) : FingerOff (-x) (-y) ↔ FingerOff x y := by
  unfold FingerOff
  rw [onFinger_neg_iff, onFinger_neg_iff]

/-! ### The regions of the finger diagram in angle coordinates -/

theorem fingerOff_of_band {x y : ℝ} (h1 : 1 / 2 < x) (h2 : x < 2 * Real.pi - 1 / 2)
    (h3 : fingerAngle x < y) (h4 : y < fingerAngle x + 2 * Real.pi) : FingerOff x y :=
  ⟨not_onFinger_of_lt h3 h4, not_onFinger_of_mem_Ioo h1 h2⟩

theorem not_onFinger_of_wedge {x y : ℝ} (h1 : x < 1) (h2 : y < 1) (h3 : -(2 * x) < y)
    (h4 : -(2 * y) < x) : ¬ OnFinger x y := by
  have hpi := Real.pi_gt_three
  have hx : -(1 / 2) < x := by linarith
  have hy : -(1 / 2) < y := by linarith
  obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_fingerAngle_le x)
  rw [onFinger_iff_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩),
    fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  intro h
  rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;> linarith

theorem fingerOff_of_wedge {x y : ℝ} (h1 : x < 1) (h2 : y < 1) (h3 : -(2 * x) < y)
    (h4 : -(2 * y) < x) : FingerOff x y :=
  ⟨not_onFinger_of_wedge h1 h2 h3 h4, not_onFinger_of_wedge h2 h1 h4 h3⟩

/-- The angles `x` and `y` lie in the bigon of the finger diagram below and to the right of the
middle crossing. With `x` and `y` exchanged this is the other bigon. -/
def FingerBigon (x y : ℝ) : Prop := x < 1 / 2 ∧ -(1 / 2) < y ∧ -(2 * x) < y ∧ x < -(2 * y)

theorem FingerBigon.fingerOff {x y : ℝ} (h : FingerBigon x y) : FingerOff x y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpi := Real.pi_gt_three
  have hx : 0 < x := by linarith
  have hy : y < 0 := by linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 (abs_fingerAngle_le x)
  obtain ⟨hy1, hy2⟩ := abs_le.1 (abs_fingerAngle_le y)
  constructor
  · rw [onFinger_iff_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩),
      fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    intro h
    rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;> linarith
  · rw [onFinger_iff_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩),
      fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    intro h
    rcases fingerBump_cases y with h' | h' | h' | h' | h' | h' | h' <;> linarith

/-- The frontier of the bigon lies on the two circles. -/
theorem onFinger_of_not_fingerBigon {x y : ℝ} (h1 : x ≤ 1 / 2) (h2 : -(1 / 2) ≤ y)
    (h3 : -(2 * x) ≤ y) (h4 : x ≤ -(2 * y)) (h : ¬ FingerBigon x y) :
    OnFinger x y ∨ OnFinger y x := by
  have hpi := Real.pi_gt_three
  have hx : 0 ≤ x := by linarith
  have hy : y ≤ 0 := by linarith
  have hxa : fingerAngle x = fingerBump x :=
    fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hya : fingerAngle y = fingerBump y :=
    fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  by_cases e1 : x = 1 / 2
  · refine Or.inr ⟨0, ?_⟩
    rw [hya, Int.cast_zero, zero_mul, add_zero, fingerBump_of_ge (by linarith) (by linarith), e1]
  by_cases e2 : y = -(1 / 2)
  · refine Or.inl ⟨0, ?_⟩
    rw [hxa, Int.cast_zero, zero_mul, add_zero, fingerBump_of_le (by linarith) (by linarith), e2]
  by_cases e3 : y = -(2 * x)
  · refine Or.inl ⟨0, ?_⟩
    rw [hxa, Int.cast_zero, zero_mul, add_zero,
      fingerBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), e3]
  by_cases e4 : x = -(2 * y)
  · refine Or.inr ⟨0, ?_⟩
    rw [hya, Int.cast_zero, zero_mul, add_zero,
      fingerBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), e4]
  exact absurd ⟨lt_of_le_of_ne h1 e1, lt_of_le_of_ne h2 (Ne.symm e2),
    lt_of_le_of_ne h3 (Ne.symm e3), lt_of_le_of_ne h4 e4⟩ h

/-- The angles `x` and `y` lie in one lift of the large region of the finger diagram: a band
along the lower circle, a band along the upper circle, or one of two wedges at the middle
crossing. -/
def FingerBig (x y : ℝ) : Prop :=
  (1 / 2 < x ∧ x < 2 * Real.pi - 1 / 2 ∧ fingerAngle x < y ∧ y < fingerAngle x + 2 * Real.pi) ∨
    (1 / 2 < y ∧ y < 2 * Real.pi - 1 / 2 ∧ fingerAngle y < x ∧
      x < fingerAngle y + 2 * Real.pi) ∨
    (x < 1 ∧ y < 1 ∧ -(2 * x) < y ∧ -(2 * y) < x) ∨
    (2 * Real.pi - 1 < x ∧ 2 * Real.pi - 1 < y ∧ y - 2 * Real.pi < -(2 * (x - 2 * Real.pi)) ∧
      x - 2 * Real.pi < -(2 * (y - 2 * Real.pi)))

theorem fingerBig_comm {x y : ℝ} : FingerBig x y ↔ FingerBig y x := by
  unfold FingerBig
  tauto

theorem fingerAngle_two_pi_sub (x : ℝ) : fingerAngle (2 * Real.pi - x) = -fingerAngle x := by
  rw [show 2 * Real.pi - x = -x + 2 * Real.pi by ring, fingerAngle_add_two_pi, fingerAngle_neg]

theorem FingerBig.two_pi_sub {x y : ℝ} (h : FingerBig x y) :
    FingerBig (2 * Real.pi - x) (2 * Real.pi - y) := by
  unfold FingerBig
  rw [fingerAngle_two_pi_sub, fingerAngle_two_pi_sub]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))

theorem FingerBig.fingerOff {x y : ℝ} (h : FingerBig x y) : FingerOff x y := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact fingerOff_of_band h1 h2 h3 h4
  · exact fingerOff_comm.1 (fingerOff_of_band h1 h2 h3 h4)
  · exact fingerOff_of_wedge h1 h2 h3 h4
  · have h5 : FingerOff (2 * Real.pi - x) (2 * Real.pi - y) :=
      fingerOff_of_wedge (by linarith) (by linarith) (by linarith) (by linarith)
    have h6 := (fingerOff_add_iff (-x) (-y) 1 1).1 (by
      rw [Int.cast_one, one_mul]
      convert h5 using 1 <;> ring)
    exact (fingerOff_neg_iff x y).1 h6

theorem fingerBig_of_lt_of_lt {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (h1 : fingerBump x < y) (h2 : fingerBump y < x) : FingerBig x y := by
  have hpi := Real.pi_gt_three
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨bx1, bx2⟩ := abs_le.1 (abs_fingerBump_le x)
  obtain ⟨by1, by2⟩ := abs_le.1 (abs_fingerBump_le y)
  by_cases hx3 : 1 / 2 < x
  · refine Or.inl ⟨hx3, by linarith, ?_, ?_⟩ <;> rw [fingerAngle_of_abs_le hx] <;> linarith
  by_cases hy3 : 1 / 2 < y
  · refine Or.inr (Or.inl ⟨hy3, by linarith, ?_, ?_⟩) <;> rw [fingerAngle_of_abs_le hy] <;>
      linarith
  refine Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, ?_, ?_⟩))
  · rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;> linarith
  · rcases fingerBump_cases y with h' | h' | h' | h' | h' | h' | h' <;> linarith

theorem fingerBig_or_bigon_of_lt_of_lt {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (h1 : fingerBump x < y) (h2 : x < fingerBump y) :
    FingerBig (x + 2 * Real.pi) y ∨ FingerBigon x y := by
  have hpi := Real.pi_gt_three
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨bx1, bx2⟩ := abs_le.1 (abs_fingerBump_le x)
  obtain ⟨by1, by2⟩ := abs_le.1 (abs_fingerBump_le y)
  by_cases hx0 : 0 ≤ x
  · have hy0 : y < 0 := by
      by_contra h
      linarith [fingerBump_nonpos (not_lt.1 h)]
    have hx0' : 0 < x := by
      by_contra h
      linarith [fingerBump_nonneg (not_lt.1 h)]
    refine Or.inr ⟨by linarith, by linarith, ?_, ?_⟩
    · rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;> linarith
    · rcases fingerBump_cases y with h' | h' | h' | h' | h' | h' | h' <;> linarith
  · have hx0' : x < 0 := not_le.1 hx0
    refine Or.inl ?_
    by_cases hx3 : x < -(1 / 2)
    · refine Or.inl ⟨by linarith, by linarith, ?_, ?_⟩ <;>
        rw [fingerAngle_add_two_pi, fingerAngle_of_abs_le hx] <;> linarith
    · have hy0 : 0 < y := by linarith [fingerBump_nonneg hx0'.le]
      have hy3 : 1 < y := by
        by_contra hc
        have hc' := not_lt.1 hc
        rcases fingerBump_cases y with h' | h' | h' | h' | h' | h' | h' <;>
          rcases fingerBump_cases x with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;> linarith
      refine Or.inr (Or.inl ⟨by linarith, by linarith, ?_, ?_⟩) <;>
        rw [fingerAngle_of_abs_le hy] <;> linarith

/-- Every point off the two circles lies in the large region or in one of the two bigons. -/
theorem exists_fingerBig_or_bigon {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (h : FingerOff x y) :
    (∃ m n : ℤ, FingerBig (x + m * (2 * Real.pi)) (y + n * (2 * Real.pi))) ∨
      FingerBigon x y ∨ FingerBigon y x := by
  have e1 : y ≠ fingerBump x := fun e => h.1 ⟨0, by simp [e, fingerAngle_of_abs_le hx]⟩
  have e2 : x ≠ fingerBump y := fun e => h.2 ⟨0, by simp [e, fingerAngle_of_abs_le hy]⟩
  rcases lt_or_gt_of_ne e1 with h1 | h1 <;> rcases lt_or_gt_of_ne e2 with h2 | h2
  · have h3 := (fingerBig_of_lt_of_lt (x := -x) (y := -y) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by rw [fingerBump_neg]; linarith) (by rw [fingerBump_neg]; linarith)).two_pi_sub
    refine Or.inl ⟨1, 1, ?_⟩
    rw [Int.cast_one, one_mul]
    convert h3 using 1 <;> ring
  · rcases fingerBig_or_bigon_of_lt_of_lt hy hx h2 h1 with h3 | h3
    · refine Or.inl ⟨0, 1, ?_⟩
      rw [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
      exact fingerBig_comm.1 h3
    · exact Or.inr (Or.inr h3)
  · rcases fingerBig_or_bigon_of_lt_of_lt hx hy h1 h2 with h3 | h3
    · refine Or.inl ⟨1, 0, ?_⟩
      rw [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
      exact h3
    · exact Or.inr (Or.inl h3)
  · refine Or.inl ⟨0, 0, ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero, add_zero]
    exact fingerBig_of_lt_of_lt hx hy h1 h2

/-- The two circles of the finger diagram cross at three points. -/
theorem onFinger_and_onFinger_iff {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    OnFinger x y ∧ OnFinger y x ↔
      (x = -(1 / 2) ∧ y = 1 / 2) ∨ (x = 0 ∧ y = 0) ∨ (x = 1 / 2 ∧ y = -(1 / 2)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨bx1, bx2⟩ := abs_le.1 (abs_fingerBump_le x)
  obtain ⟨by1, by2⟩ := abs_le.1 (abs_fingerBump_le y)
  rw [onFinger_iff_of_abs_lt (by
      rw [fingerAngle_of_abs_le hx, abs_lt]
      constructor <;> linarith),
    onFinger_iff_of_abs_lt (by
      rw [fingerAngle_of_abs_le hy, abs_lt]
      constructor <;> linarith),
    fingerAngle_of_abs_le hx, fingerAngle_of_abs_le hy]
  constructor
  · rintro ⟨h1, h2⟩
    rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h'
    · exfalso; linarith
    · exfalso; linarith
    · have h3 := fingerBump_of_le (x := y) (by linarith) (by linarith)
      exact Or.inl ⟨by linarith, by linarith⟩
    · rcases fingerBump_cases y with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;>
        exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · have h3 := fingerBump_of_ge (x := y) (by linarith) (by linarith)
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exfalso; linarith
    · exfalso; linarith
  · have e1 : fingerBump (-(1 / 2)) = 1 / 2 := fingerBump_of_ge (by norm_num) (by norm_num)
    have e2 : fingerBump (1 / 2) = -(1 / 2) := fingerBump_of_le (by norm_num) (by norm_num)
    have e3 : fingerBump 0 = 0 := by
      rw [fingerBump_of_abs_le (by norm_num)]
      norm_num
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨e1.symm, e2.symm⟩
    · exact ⟨e3.symm, e3.symm⟩
    · exact ⟨e2.symm, e1.symm⟩

/-- Between two consecutive crossings the lower circle does not meet the upper circle. -/
theorem not_onFinger_fingerAngle {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) 0 ∨ x ∈ Ioo (0 : ℝ) (1 / 2) ∨
    x ∈ Ioo (1 / 2 : ℝ) (2 * Real.pi - 1 / 2)) : ¬ OnFinger (fingerAngle x) x := by
  have hpi := Real.pi_gt_three
  have key : ∀ y : ℝ, -(1 / 2) < y → y < 1 / 2 → y ≠ 0 → ¬ OnFinger (fingerAngle y) y := by
    intro y h1 h2 h0
    obtain ⟨b1, b2⟩ := abs_le.1 (abs_fingerBump_le y)
    obtain ⟨c1, c2⟩ := abs_le.1 (abs_fingerBump_le (fingerBump y))
    rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
      onFinger_iff_of_abs_lt (by
        rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), abs_lt]
        constructor <;> linarith),
      fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    intro h
    rcases lt_or_gt_of_ne h0 with h0 | h0 <;>
      rcases fingerBump_cases y with h' | h' | h' | h' | h' | h' | h' <;>
      rcases fingerBump_cases (fingerBump y) with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;>
      linarith
  rcases hx with hx | hx | hx
  · exact key x hx.1 (by linarith [hx.2]) hx.2.ne
  · exact key x (by linarith [hx.1]) hx.2 hx.1.ne'
  · exact not_onFinger_of_mem_Ioo hx.1 hx.2

/-- A point pushed off a long arc of the lower circle lies off both circles. -/
theorem fingerOff_add_of_mem_Ioo {x ξ η : ℝ} (h1 : 1 / 2 < x + ξ)
    (h2 : x + ξ < 2 * Real.pi - 1 / 2) (h3 : 2 * |ξ| < |η|) (h4 : |η| ≤ 1) :
    FingerOff (x + ξ) (fingerAngle x + η) :=
  ⟨not_onFinger_add h3 h4, not_onFinger_of_mem_Ioo h1 h2⟩

/-- A point pushed upwards off the arc of the lower circle between the first two crossings lies
off both circles. -/
theorem fingerOff_add_of_mem_Icc {x ξ η : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x ≤ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (h3 : 2 * |ξ| < η) (h4 : -(1 / 2) < x + ξ) :
    FingerOff (x + ξ) (fingerAngle x + η) := by
  have hpi := Real.pi_gt_three
  refine ⟨not_onFinger_add (by rwa [abs_of_pos hη]) (by rw [abs_of_pos hη]; linarith), ?_⟩
  obtain ⟨h5, h6⟩ := abs_le.1 (show |ξ| ≤ η / 2 by linarith)
  have hxa : fingerAngle x = fingerBump x :=
    fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_fingerBump_le x)
  obtain ⟨c1, c2⟩ := abs_le.1 (abs_fingerBump_le (fingerBump x + η))
  have hb : 0 ≤ fingerBump x := fingerBump_nonneg hx'
  rw [hxa, onFinger_iff_of_abs_lt (by
      rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), abs_lt]
      constructor <;> linarith),
    fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  intro h
  rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;>
    rcases fingerBump_cases (fingerBump x + η) with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;>
    linarith

/-- The arc of the lower circle between the last two crossings lies in the closure of the
bigon. -/
theorem fingerAngle_mem_bigon_closure {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -(1 / 2) ≤ fingerAngle x ∧ -(2 * x) ≤ fingerAngle x ∧ x ≤ -(2 * fingerAngle x) := by
  have hpi := Real.pi_gt_three
  rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  rcases fingerBump_cases x with h' | h' | h' | h' | h' | h' | h' <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A point of the closure of the bigon, moved towards a point of the bigon, lies in the
bigon. -/
theorem FingerBigon.add_mul_sub {a b x y s : ℝ} (h : FingerBigon a b) (h1 : x ≤ 1 / 2)
    (h2 : -(1 / 2) ≤ y) (h3 : -(2 * x) ≤ y) (h4 : x ≤ -(2 * y)) (hs : 0 < s) (hs' : s ≤ 1) :
    FingerBigon (x + s * (a - x)) (y + s * (b - y)) := by
  obtain ⟨k1, k2, k3, k4⟩ := h
  have e : 0 ≤ 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg e (sub_nonneg.2 h1), mul_pos hs (sub_pos.2 k1)]
  · nlinarith [mul_nonneg e (sub_nonneg.2 h2), mul_pos hs (sub_pos.2 k2)]
  · nlinarith [mul_nonneg e (sub_nonneg.2 h3), mul_pos hs (sub_pos.2 k3)]
  · nlinarith [mul_nonneg e (sub_nonneg.2 h4), mul_pos hs (sub_pos.2 k4)]


/-! ### More on the angle coordinates -/

/-- Two pairs of angles give the same point exactly when they differ by multiples of `2π`. -/
theorem cliffordPoint_eq_iff {z z' : ℂ} : cliffordPoint z' = cliffordPoint z ↔
    (∃ k : ℤ, z'.re = z.re + k * (2 * Real.pi)) ∧ ∃ l : ℤ, z'.im = z.im + l * (2 * Real.pi) := by
  refine ⟨fun h => ?_, fun h => cliffordPoint_eq_of h.1 h.2⟩
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  have h1 : (cliffordPoint z' : ℂ × ℂ).1 = (cliffordPoint z : ℂ × ℂ).1 := by rw [h]
  have h2 : (cliffordPoint z' : ℂ × ℂ).2 = (cliffordPoint z : ℂ × ℂ).2 := by rw [h]
  rw [cliffordPoint_fst, cliffordPoint_fst, div_left_inj' hcne, exp_eq_exp_iff_exists_int] at h1
  rw [cliffordPoint_snd, cliffordPoint_snd, div_left_inj' hcne, exp_eq_exp_iff_exists_int] at h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨⟨k, ?_⟩, ⟨l, ?_⟩⟩
  · have h3 := congrArg Complex.im hk
    simpa using h3
  · have h3 := congrArg Complex.im hl
    simpa using h3

/-- Angles are determined by the point within a window of width less than `2π`. -/
theorem eq_of_cliffordPoint_eq {z z' : ℂ} (h : cliffordPoint z' = cliffordPoint z)
    (h1 : |z'.re - z.re| < 2 * Real.pi) (h2 : |z'.im - z.im| < 2 * Real.pi) : z' = z := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := cliffordPoint_eq_iff.1 h
  have e1 := eq_zero_of_abs_lt_two_pi h1 (n := k) (by linarith)
  have e2 := eq_zero_of_abs_lt_two_pi h2 (n := l) (by linarith)
  exact Complex.ext (by linarith) (by linarith)

/-- Every point of the Clifford torus has angles in the interval `[-π, π]`. -/
theorem exists_cliffordPoint_eq_of_abs_le {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hp : p ∈
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) :
    ∃ z : ℂ, |z.re| ≤ Real.pi ∧ |z.im| ≤ Real.pi ∧ cliffordPoint z = p := by
  have hpi := Real.pi_pos
  have key : ∀ x ∈ Ioc 0 (2 * Real.pi), ∃ (x' : ℝ) (k : ℤ), |x'| ≤ Real.pi ∧
      x' = x + k * (2 * Real.pi) := by
    intro x hx
    by_cases h : x ≤ Real.pi
    · exact ⟨x, 0, abs_le.2 ⟨by linarith [hx.1], h⟩, by simp⟩
    · exact ⟨x - 2 * Real.pi, -1, abs_le.2 ⟨by linarith, by linarith [hx.2]⟩, by
        push_cast
        ring⟩
  obtain ⟨z, hx, hy, rfl⟩ := exists_cliffordPoint_eq hp
  obtain ⟨x', k, hx', hk⟩ := key _ hx
  obtain ⟨y', l, hy', hl⟩ := key _ hy
  exact ⟨⟨x', y'⟩, hx', hy', cliffordPoint_eq_of ⟨k, hk⟩ ⟨l, hl⟩⟩

/-- The angle coordinates followed by a homeomorphism of the plane, as a chart of the Clifford
torus onto the open unit disc. -/
noncomputable def cliffordChartComp (ψ : ℂ ≃ₜ ℂ) :
    OpenPartialHomeomorph
      ↥({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) ℂ :=
  (cliffordChart.trans ψ.symm.toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.ofSet (Metric.ball 0 1) Metric.isOpen_ball)

theorem cliffordChartComp_target {ψ : ℂ ≃ₜ ℂ}
    (hψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z ∈ Metric.ball (0 : ℂ) 1) :
    (cliffordChartComp ψ).target = Metric.ball 0 1 := by
  ext z
  simp only [cliffordChartComp, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.ofSet_target, OpenPartialHomeomorph.ofSet_symm,
    Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_inter_iff, mem_preimage,
    cliffordChart_target]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hψ z h⟩

theorem cliffordChartComp_symm_apply (ψ : ℂ ≃ₜ ℂ) (z : ℂ) :
    (((cliffordChartComp ψ).symm z :) : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) =
      cliffordPoint (ψ z) := rfl

/-- The angle coordinates are injective on the closed unit disc. -/
theorem injOn_cliffordPoint_closedBall : InjOn cliffordPoint (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  have hpi := Real.pi_gt_three
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  refine eq_of_cliffordPoint_eq h ?_ ?_
  · calc |z.re - w.re| ≤ |z.re| + |w.re| := abs_sub _ _
      _ ≤ ‖z‖ + ‖w‖ := add_le_add (abs_re_le_norm z) (abs_re_le_norm w)
      _ < 2 * Real.pi := by linarith
  · calc |z.im - w.im| ≤ |z.im| + |w.im| := abs_sub _ _
      _ ≤ ‖z‖ + ‖w‖ := add_le_add (abs_im_le_norm z) (abs_im_le_norm w)
      _ < 2 * Real.pi := by linarith

/-- The image of an open subset of the unit disc under the angle coordinates is open in the
Clifford torus: it is the trace of an open subset of the sphere. -/
theorem exists_isOpen_inter_eq_cliffordPoint_image {Q : Set ℂ} (hQo : IsOpen Q)
    (hQb : Q ⊆ Metric.ball 0 1) :
    ∃ U : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}, IsOpen U ∧
      U ∩ ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) =
        cliffordPoint '' Q := by
  have h1 : IsOpen (cliffordChart.symm '' Q) :=
    cliffordChart.symm.isOpen_image_of_subset_source hQo (by
      rw [OpenPartialHomeomorph.symm_source, cliffordChart_target]
      exact hQb)
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 h1
  refine ⟨U, hU, ?_⟩
  ext p
  constructor
  · rintro ⟨hpU, hpT⟩
    have h2 : (⟨p, hpT⟩ : Subtype _) ∈ Subtype.val ⁻¹' U := hpU
    rw [hU'] at h2
    obtain ⟨z, hz, hz'⟩ := h2
    exact ⟨z, hz, by rw [← cliffordChart_symm_apply, hz']⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, cliffordPoint_mem z⟩
    have h2 : cliffordChart.symm z ∈ Subtype.val ⁻¹' U := by
      rw [hU']
      exact ⟨z, hz, rfl⟩
    exact h2

/-- Let `f` be a continuous map to a Hausdorff space whose image lies in `T`, and let `Q` be a
connected set whose image is open in `T` and lies off `C`, such that the rest of a compact set
`K` around `Q` is mapped into `C`. Then the image of `Q` is a whole connected component of the
complement of `C` in `T`. -/
theorem connectedComponentIn_eq_image_of_isOpen {X Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Z] {f : Z → X} (hf : Continuous f) {T C U : Set X} {Q K : Set Z}
    (hU : IsOpen U) (hUT : U ∩ T = f '' Q) (hT : ∀ z, f z ∈ T) (hQc : IsPreconnected Q)
    (hK : IsCompact K) (hQK : Q ⊆ K) (hQ : ∀ z ∈ Q, f z ∉ C) (hfr : ∀ z ∈ K, z ∉ Q → f z ∈ C)
    {y : X} (hy : y ∈ f '' Q) : connectedComponentIn (T \ C) y = f '' Q := by
  have hsub : f '' Q ⊆ T \ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hT z, hQ z hz⟩
  refine Subset.antisymm ?_ ((hQc.image _ hf.continuousOn).subset_connectedComponentIn hy hsub)
  have hV : IsOpen (f '' K)ᶜ := (hK.image hf).isClosed.isOpen_compl
  have hF : IsPreconnected (connectedComponentIn (T \ C) y) :=
    isPreconnected_connectedComponentIn
  have hFsub : connectedComponentIn (T \ C) y ⊆ T \ C := connectedComponentIn_subset _ _
  have hyF : y ∈ connectedComponentIn (T \ C) y := mem_connectedComponentIn (hsub hy)
  have hcover : connectedComponentIn (T \ C) y ⊆ U ∪ (f '' K)ᶜ := by
    intro p hp
    by_cases hpK : p ∈ f '' K
    · obtain ⟨z, hz, rfl⟩ := hpK
      by_cases hzQ : z ∈ Q
      · have h1 : f z ∈ U ∩ T := by
          rw [hUT]
          exact ⟨z, hzQ, rfl⟩
        exact Or.inl h1.1
      · exact absurd (hfr z hz hzQ) (hFsub hp).2
    · exact Or.inr hpK
  have hyU : y ∈ U := by
    have h1 : y ∈ U ∩ T := by
      rw [hUT]
      exact hy
    exact h1.1
  intro p hp
  by_contra hpQ
  have hpU : p ∉ U := fun h => hpQ (by
    rw [← hUT]
    exact ⟨h, (hFsub hp).1⟩)
  have hpV : p ∈ (f '' K)ᶜ := (hcover hp).resolve_left hpU
  obtain ⟨q, hqF, hqU, hqV⟩ := hF U _ hU hV hcover ⟨y, hyF, hyU⟩ ⟨p, hp, hpV⟩
  have h1 : q ∈ f '' Q := by
    rw [← hUT]
    exact ⟨hqU, (hFsub hqF).1⟩
  exact hqV (image_mono hQK h1)

/-- A connected open subset `Q` of the unit disc of the angle plane, off a set `C` of the
sphere and with the rest of a compact set around it on `C`, gives a whole connected component
of the complement of `C` in the Clifford torus. -/
theorem connectedComponentIn_cliffordPoint_image {C : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    {Q K : Set ℂ} (hQo : IsOpen Q) (hQc : IsPreconnected Q) (hQb : Q ⊆ Metric.ball 0 1)
    (hK : IsCompact K) (hQK : Q ⊆ K) (hQ : ∀ z ∈ Q, cliffordPoint z ∉ C)
    (hfr : ∀ z ∈ K, z ∉ Q → cliffordPoint z ∈ C) {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ cliffordPoint '' Q) :
    connectedComponentIn
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \ C)
      y = cliffordPoint '' Q := by
  obtain ⟨U, hU, hUT⟩ := exists_isOpen_inter_eq_cliffordPoint_image hQo hQb
  exact connectedComponentIn_eq_image_of_isOpen continuous_cliffordPoint hU hUT cliffordPoint_mem
    hQc hK hQK hQ hfr hy

/-- The image of a convex open subset of the unit disc under the angle coordinates is an open
disc. -/
theorem nonempty_homeomorph_cliffordPoint_image {Q : Set ℂ} (hQo : IsOpen Q)
    (hQc : Convex ℝ Q) (hQne : Q.Nonempty) (hQb : Q ⊆ Metric.ball 0 1) :
    Nonempty (↥(cliffordPoint '' Q) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hemb : Topology.IsEmbedding (fun z : ↥Q => cliffordPoint (z : ℂ)) := by
    have : CompactSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have h1 : Topology.IsClosedEmbedding
        (fun z : ↥(Metric.closedBall (0 : ℂ) 1) => cliffordPoint (z : ℂ)) :=
      (continuous_cliffordPoint.comp continuous_subtype_val).isClosedEmbedding
        fun z w h => Subtype.ext (injOn_cliffordPoint_closedBall z.2 w.2 h)
    exact h1.isEmbedding.comp
      (Topology.IsEmbedding.inclusion (hQb.trans Metric.ball_subset_closedBall))
  have hrange : range (fun z : ↥Q => cliffordPoint (z : ℂ)) = cliffordPoint '' Q := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hQc
    (by rwa [hQo.interior_eq]) (Metric.isBounded_ball.subset hQb)
  rw [hQo.interior_eq] at he
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image Q).trans (Homeomorph.setCongr he))⟩

/-- A subset of the plane cut out by four strict linear inequalities is open and convex. -/
theorem isOpen_and_convex_setOf_four_lt (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : ℝ) :
    IsOpen {z : ℂ | a₁ * z.re + b₁ * z.im < c₁ ∧ a₂ * z.re + b₂ * z.im < c₂ ∧
      a₃ * z.re + b₃ * z.im < c₃ ∧ a₄ * z.re + b₄ * z.im < c₄} ∧
    Convex ℝ {z : ℂ | a₁ * z.re + b₁ * z.im < c₁ ∧ a₂ * z.re + b₂ * z.im < c₂ ∧
      a₃ * z.re + b₃ * z.im < c₃ ∧ a₄ * z.re + b₄ * z.im < c₄} := by
  have hlin : ∀ a b : ℝ, IsLinearMap ℝ (fun z : ℂ => a * z.re + b * z.im) := fun a b =>
    ⟨fun x y => by simp only [add_re, add_im]; ring, fun r x => by
      simp only [real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]
      ring⟩
  have hopen : ∀ a b c : ℝ, IsOpen {z : ℂ | a * z.re + b * z.im < c} := fun a b c =>
    isOpen_lt (by fun_prop) continuous_const
  exact ⟨(hopen _ _ _).and ((hopen _ _ _).and ((hopen _ _ _).and (hopen _ _ _))),
    (convex_halfSpace_lt (hlin _ _) _).inter ((convex_halfSpace_lt (hlin _ _) _).inter
      ((convex_halfSpace_lt (hlin _ _) _).inter (convex_halfSpace_lt (hlin _ _) _)))⟩

/-- The lifts of the large region of the finger diagram form a connected subset of the angle
plane. -/
theorem isPreconnected_setOf_fingerBig : IsPreconnected {z : ℂ | FingerBig z.re z.im} := by
  have hpi := Real.pi_gt_three
  have hV : IsPreconnected {z : ℂ | 1 / 2 < z.re ∧ z.re < 2 * Real.pi - 1 / 2 ∧
      fingerAngle z.re < z.im ∧ z.im < fingerAngle z.re + 2 * Real.pi} := by
    have h : {z : ℂ | 1 / 2 < z.re ∧ z.re < 2 * Real.pi - 1 / 2 ∧
        fingerAngle z.re < z.im ∧ z.im < fingerAngle z.re + 2 * Real.pi} =
        (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) + ((fingerAngle q.1 + q.2 : ℝ) : ℂ) * I) ''
          (Ioo (1 / 2) (2 * Real.pi - 1 / 2) ×ˢ Ioo 0 (2 * Real.pi)) := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(z.re, z.im - fingerAngle z.re), ⟨⟨h1, h2⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · change 0 < z.im - fingerAngle z.re
          linarith
        · change z.im - fingerAngle z.re < 2 * Real.pi
          linarith
        · apply Complex.ext <;> simp
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        have e1 : (((a : ℝ) : ℂ) + ((fingerAngle a + b : ℝ) : ℂ) * I).re = a := by simp
        have e2 : (((a : ℝ) : ℂ) + ((fingerAngle a + b : ℝ) : ℂ) * I).im = fingerAngle a + b := by
          simp
        change 1 / 2 < (((a : ℝ) : ℂ) + ((fingerAngle a + b : ℝ) : ℂ) * I).re ∧ _
        rw [e1, e2]
        have h3' : 0 < b := h3
        have h4' : b < 2 * Real.pi := h4
        exact ⟨h1, h2, by linarith, by linarith⟩
    rw [h]
    refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    exact (continuous_ofReal.comp continuous_fst).add ((continuous_ofReal.comp
      ((continuous_fingerAngle.comp continuous_fst).add continuous_snd)).mul continuous_const)
  have hH : IsPreconnected {z : ℂ | 1 / 2 < z.im ∧ z.im < 2 * Real.pi - 1 / 2 ∧
      fingerAngle z.im < z.re ∧ z.re < fingerAngle z.im + 2 * Real.pi} := by
    have h : {z : ℂ | 1 / 2 < z.im ∧ z.im < 2 * Real.pi - 1 / 2 ∧
        fingerAngle z.im < z.re ∧ z.re < fingerAngle z.im + 2 * Real.pi} =
        (fun z : ℂ => ((z.im : ℝ) : ℂ) + ((z.re : ℝ) : ℂ) * I) ''
          {z : ℂ | 1 / 2 < z.re ∧ z.re < 2 * Real.pi - 1 / 2 ∧
            fingerAngle z.re < z.im ∧ z.im < fingerAngle z.re + 2 * Real.pi} := by
      ext z
      constructor
      · intro hz
        refine ⟨((z.im : ℝ) : ℂ) + ((z.re : ℝ) : ℂ) * I, ?_, by apply Complex.ext <;> simp⟩
        simpa using hz
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [h]
    exact hV.image _ (Continuous.continuousOn (by fun_prop))
  have hK : IsPreconnected {z : ℂ | z.re < 1 ∧ z.im < 1 ∧ -(2 * z.re) < z.im ∧
      -(2 * z.im) < z.re} := by
    have h : {z : ℂ | z.re < 1 ∧ z.im < 1 ∧ -(2 * z.re) < z.im ∧ -(2 * z.im) < z.re} =
        {z : ℂ | 1 * z.re + 0 * z.im < 1 ∧ 0 * z.re + 1 * z.im < 1 ∧
          (-2) * z.re + (-1) * z.im < 0 ∧ (-1) * z.re + (-2) * z.im < 0} := by
      ext z
      simp only [mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [h]
    exact (isOpen_and_convex_setOf_four_lt _ _ _ _ _ _ _ _ _ _ _ _).2.isPreconnected
  have hK' : IsPreconnected {z : ℂ | 2 * Real.pi - 1 < z.re ∧ 2 * Real.pi - 1 < z.im ∧
      z.im - 2 * Real.pi < -(2 * (z.re - 2 * Real.pi)) ∧
      z.re - 2 * Real.pi < -(2 * (z.im - 2 * Real.pi))} := by
    have h : {z : ℂ | 2 * Real.pi - 1 < z.re ∧ 2 * Real.pi - 1 < z.im ∧
        z.im - 2 * Real.pi < -(2 * (z.re - 2 * Real.pi)) ∧
        z.re - 2 * Real.pi < -(2 * (z.im - 2 * Real.pi))} =
        {z : ℂ | (-1) * z.re + 0 * z.im < 1 - 2 * Real.pi ∧
          0 * z.re + (-1) * z.im < 1 - 2 * Real.pi ∧
          2 * z.re + 1 * z.im < 6 * Real.pi ∧ 1 * z.re + 2 * z.im < 6 * Real.pi} := by
      ext z
      simp only [mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [h]
    exact (isOpen_and_convex_setOf_four_lt _ _ _ _ _ _ _ _ _ _ _ _).2.isPreconnected
  have hset : {z : ℂ | FingerBig z.re z.im} =
      (({z : ℂ | 1 / 2 < z.re ∧ z.re < 2 * Real.pi - 1 / 2 ∧
          fingerAngle z.re < z.im ∧ z.im < fingerAngle z.re + 2 * Real.pi} ∪
        {z : ℂ | 1 / 2 < z.im ∧ z.im < 2 * Real.pi - 1 / 2 ∧
          fingerAngle z.im < z.re ∧ z.re < fingerAngle z.im + 2 * Real.pi}) ∪
        {z : ℂ | z.re < 1 ∧ z.im < 1 ∧ -(2 * z.re) < z.im ∧ -(2 * z.im) < z.re}) ∪
        {z : ℂ | 2 * Real.pi - 1 < z.re ∧ 2 * Real.pi - 1 < z.im ∧
          z.im - 2 * Real.pi < -(2 * (z.re - 2 * Real.pi)) ∧
          z.re - 2 * Real.pi < -(2 * (z.im - 2 * Real.pi))} := by
    ext z
    simp only [FingerBig, mem_ofPred_eq, mem_union]
    tauto
  have e0 : fingerAngle Real.pi = 0 := by
    rw [fingerAngle_of_abs_le (by rw [abs_of_pos Real.pi_pos]),
      fingerBump_eq_zero (by rw [abs_of_pos Real.pi_pos]; linarith)]
  have e1 : fingerAngle (3 / 4) = -(1 / 2) := by
    rw [fingerAngle_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
      fingerBump_of_le (by norm_num) (by norm_num)]
  have e2 : fingerAngle (2 * Real.pi - 3 / 4) = 1 / 2 := by
    rw [fingerAngle_two_pi_sub, e1, neg_neg]
  rw [hset]
  refine ((hV.union ((Real.pi : ℂ) + (Real.pi : ℂ) * I) ?_ ?_ hH).union (((3 / 4 : ℝ) : ℂ))
    ?_ ?_ hK).union (((2 * Real.pi - 3 / 4 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) ?_ ?_ hK'
  · simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, e0]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, e0]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine Or.inl ?_
    simp only [mem_ofPred_eq, ofReal_re, ofReal_im, e1]
    exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  · simp only [mem_ofPred_eq, ofReal_re, ofReal_im]
    norm_num
  · refine Or.inl (Or.inl ?_)
    simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, e2]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The finger diagram on the Clifford torus -/

/-- The angle of the shear of the finger move at the complex number `z`: the profile of the
finger at the argument of `z`, scaled so that it is continuous at `0`. -/
noncomputable def fingerShear (z : ℂ) : ℝ := √2 * ‖z‖ * fingerBump (arg z)

theorem continuous_fingerShear : Continuous fingerShear := by
  have hpi := Real.pi_gt_three
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ slitPlane
  · exact (continuous_const.mul continuous_norm).continuousAt.mul
      (continuous_fingerBump.continuousAt.comp (continuousAt_arg hz))
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hz
    rcases hz.1.lt_or_eq with hre | hre
    · have h0 : ∀ w : ℂ, w.re < 0 → fingerShear w = 0 := by
        intro w hw
        have h1 : ¬ |arg w| ≤ Real.pi / 2 := fun h =>
          not_le.2 hw (abs_arg_le_pi_div_two_iff.1 h)
        unfold fingerShear
        rw [fingerBump_eq_zero (by linarith [not_le.1 h1]), mul_zero]
      have h1 : fingerShear =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hre] with w hw
        exact h0 w hw
      exact continuousAt_const.congr h1.symm
    · obtain rfl : z = 0 := Complex.ext hre hz.2
      have h1 : fingerShear 0 = 0 := by simp [fingerShear]
      rw [ContinuousAt, h1]
      refine squeeze_zero_norm (a := fun w => √2 * ‖w‖) (fun w => ?_) ?_
      · rw [Real.norm_eq_abs]
        unfold fingerShear
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc √2 * ‖w‖ * |fingerBump (arg w)| ≤ √2 * ‖w‖ * 1 := by
              gcongr
              linarith [abs_fingerBump_le (arg w)]
          _ = √2 * ‖w‖ := mul_one _
      · have h2 : Continuous fun w : ℂ => √2 * ‖w‖ := continuous_const.mul continuous_norm
        simpa using h2.tendsto 0

theorem fingerShear_exp_div (x : ℝ) : fingerShear (exp (x * I) / (√2 : ℝ)) = fingerAngle x := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h1 : arg (exp (x * I) / (√2 : ℝ)) = toIocMod Real.two_pi_pos (-Real.pi) x := by
    rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, arg_real_mul _ (inv_pos.2 hc), arg_exp_mul_I]
  unfold fingerShear fingerAngle
  rw [h1, norm_div, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hc.le,
    mul_one_div_cancel hc.ne', one_mul]

/-- The homeomorphism of `ℂ × ℂ` that turns the second coordinate by the shear angle of the
first one. -/
noncomputable def fingerTwistProd : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (p.1, p.2 * exp (fingerShear p.1 * I))
  invFun p := (p.1, p.2 * exp (-(fingerShear p.1 * I)))
  left_inv p := by simp [mul_assoc, ← Complex.exp_add]
  right_inv p := by simp [mul_assoc, ← Complex.exp_add]
  continuous_toFun := by
    have h := continuous_fingerShear
    fun_prop
  continuous_invFun := by
    have h := continuous_fingerShear
    fun_prop

/-- The homeomorphism of the unit sphere of `ℂ × ℂ` that turns the second coordinate by the
shear angle of the first one: it carries the standard lower circle to the lower circle of the
finger diagram. -/
noncomputable def fingerTwist :
    {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  fingerTwistProd.subtype fun p => by
    change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ↔ ‖p.1‖ ^ 2 + ‖p.2 * exp (fingerShear p.1 * I)‖ ^ 2 = 1
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem coe_fingerTwist (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    (fingerTwist p : ℂ × ℂ) =
      ((p : ℂ × ℂ).1, (p : ℂ × ℂ).2 * exp (fingerShear (p : ℂ × ℂ).1 * I)) := rfl

/-- The homeomorphism of the unit sphere of `ℂ × ℂ` that turns the first coordinate by the
shear angle of the second one: it carries the standard upper circle to the upper circle of the
finger diagram. -/
noncomputable def fingerTwistUpper :
    {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  (((Homeomorph.prodComm ℂ ℂ).trans fingerTwistProd).trans (Homeomorph.prodComm ℂ ℂ)).subtype
    fun p => by
      change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ↔ ‖p.1 * exp (fingerShear p.2 * I)‖ ^ 2 + ‖p.2‖ ^ 2 = 1
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem coe_fingerTwistUpper (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    (fingerTwistUpper p : ℂ × ℂ) =
      ((p : ℂ × ℂ).1 * exp (fingerShear (p : ℂ × ℂ).2 * I), (p : ℂ × ℂ).2) := rfl

theorem coe_fingerTwist_symm (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    (fingerTwist.symm p : ℂ × ℂ) =
      ((p : ℂ × ℂ).1, (p : ℂ × ℂ).2 * exp (-(fingerShear (p : ℂ × ℂ).1 * I))) := rfl

theorem coe_fingerTwistUpper_symm (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    (fingerTwistUpper.symm p : ℂ × ℂ) =
      ((p : ℂ × ℂ).1 * exp (-(fingerShear (p : ℂ × ℂ).2 * I)), (p : ℂ × ℂ).2) := rfl

/-- A homeomorphism of the sphere that keeps the norms of the two coordinates keeps every subset
given by a relation between these norms, such as the two solid tori. -/
theorem image_setOf_norm_eq
    (e : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
    (he : ∀ p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ‖(e p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).1‖ ∧ ‖(e p : ℂ × ℂ).2‖ = ‖(p : ℂ × ℂ).2‖)
    (R : ℝ → ℝ → Prop) :
    e '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | R ‖(p : ℂ × ℂ).1‖ ‖(p : ℂ × ℂ).2‖} =
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | R ‖(p : ℂ × ℂ).1‖ ‖(p : ℂ × ℂ).2‖} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change R _ _
    rw [(he q).1, (he q).2]
    exact hq
  · intro hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    have h := he (e.symm p)
    rw [e.apply_symm_apply] at h
    change R _ _
    rw [← h.1, ← h.2]
    exact hp

theorem norm_fingerTwist (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    ‖(fingerTwist p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).1‖ ∧
      ‖(fingerTwist p : ℂ × ℂ).2‖ = ‖(p : ℂ × ℂ).2‖ := by
  rw [coe_fingerTwist]
  exact ⟨rfl, by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]⟩

theorem norm_fingerTwistUpper (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    ‖(fingerTwistUpper p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).1‖ ∧
      ‖(fingerTwistUpper p : ℂ × ℂ).2‖ = ‖(p : ℂ × ℂ).2‖ := by
  rw [coe_fingerTwistUpper]
  exact ⟨by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one], rfl⟩

section FingerCircles

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- In angle coordinates the lower circle of the finger diagram is the graph of the profile. -/
theorem cliffordPoint_mem_range_fingerLower
    (hα : ∀ i u, (α i u : ℂ × ℂ) =
      ((u : ℂ) / √2, exp (fingerShear ((u : ℂ) / √2) * I) / √2)) (z : ℂ) :
    cliffordPoint z ∈ range (Function.uncurry α) ↔ OnFinger z.re z.im := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  constructor
  · rintro ⟨⟨i, u⟩, hu⟩
    have h1 : (α i u : ℂ × ℂ).1 = (cliffordPoint z : ℂ × ℂ).1 := by
      rw [show α i u = cliffordPoint z from hu]
    have h2 : (α i u : ℂ × ℂ).2 = (cliffordPoint z : ℂ × ℂ).2 := by
      rw [show α i u = cliffordPoint z from hu]
    rw [hα, cliffordPoint_fst] at h1
    rw [hα, cliffordPoint_snd] at h2
    simp only at h1 h2
    rw [h1, fingerShear_exp_div, div_left_inj' hcne, exp_eq_exp_iff_exists_int] at h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨-n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨(0, Circle.exp z.re), Subtype.ext ?_⟩
    change (α 0 (Circle.exp z.re) : ℂ × ℂ) = _
    rw [hα, Circle.coe_exp]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst]
    · rw [cliffordPoint_snd]
      simp only
      rw [fingerShear_exp_div, hn]
      congr 1
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩

/-- In angle coordinates the upper circle of the finger diagram is the graph of the profile over
the second angle. -/
theorem cliffordPoint_mem_range_fingerUpper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) =
      (exp (fingerShear ((u : ℂ) / √2) * I) / √2, (u : ℂ) / √2)) (z : ℂ) :
    cliffordPoint z ∈ range (Function.uncurry β) ↔ OnFinger z.im z.re := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  constructor
  · rintro ⟨⟨j, u⟩, hu⟩
    have h1 : (β j u : ℂ × ℂ).1 = (cliffordPoint z : ℂ × ℂ).1 := by
      rw [show β j u = cliffordPoint z from hu]
    have h2 : (β j u : ℂ × ℂ).2 = (cliffordPoint z : ℂ × ℂ).2 := by
      rw [show β j u = cliffordPoint z from hu]
    rw [hβ, cliffordPoint_fst] at h1
    rw [hβ, cliffordPoint_snd] at h2
    simp only at h1 h2
    rw [h2, fingerShear_exp_div, div_left_inj' hcne, exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨-n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨(0, Circle.exp z.im), Subtype.ext ?_⟩
    change (β 0 (Circle.exp z.im) : ℂ × ℂ) = _
    rw [hβ, Circle.coe_exp]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst]
      simp only
      rw [fingerShear_exp_div, hn]
      congr 1
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
    · rw [cliffordPoint_snd]

/-- Every point of the lower circle of the finger diagram has angle coordinates. -/
theorem exists_cliffordPoint_eq_fingerLower
    (hα : ∀ i u, (α i u : ℂ × ℂ) =
      ((u : ℂ) / √2, exp (fingerShear ((u : ℂ) / √2) * I) / √2)) (i : Fin 1) (u : Circle) :
    ∃ z : ℂ, cliffordPoint z = α i u := by
  refine ⟨⟨arg (u : ℂ), fingerShear ((u : ℂ) / √2)⟩, Subtype.ext ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [Circle.norm_coe, ofReal_one, one_mul] at h
  rw [hα]
  refine Prod.ext ?_ ?_
  · rw [cliffordPoint_fst]
    simp only
    rw [h]
  · rw [cliffordPoint_snd]

end FingerCircles

/-! ### Crossings and charts of the finger diagram -/

/-- The angles of the three crossing points of the finger diagram. -/
noncomputable def fingerCenter (p : Fin 3) : ℂ :=
  ⟨((p : ℕ) : ℝ) / 2 - 1 / 2, 1 / 2 - ((p : ℕ) : ℝ) / 2⟩

theorem fingerCenter_zero : fingerCenter 0 = ⟨-(1 / 2), 1 / 2⟩ := by
  apply Complex.ext <;> simp [fingerCenter]

theorem fingerCenter_one : fingerCenter 1 = 0 := by
  apply Complex.ext <;> simp [fingerCenter]

theorem fingerCenter_two : fingerCenter 2 = ⟨1 / 2, -(1 / 2)⟩ := by
  apply Complex.ext
  · simp [fingerCenter]
    norm_num
  · simp [fingerCenter]
    norm_num

/-- The frame of the chart at the crossing `p`: an affine map of the plane that carries the real
axis to the lower circle and the imaginary axis to the upper circle near the crossing. -/
noncomputable def fingerFrame (p : Fin 3) (z : ℂ) : ℂ :=
  fingerCenter p + if p = 1 then ⟨(z.re - 2 * z.im) / 12, (z.im - 2 * z.re) / 12⟩
    else ⟨z.re / 4, -(z.im / 4)⟩

theorem fingerFrame_zero (z : ℂ) : fingerFrame 0 z = ⟨-(1 / 2) + z.re / 4, 1 / 2 - z.im / 4⟩ := by
  apply Complex.ext <;> simp [fingerFrame, fingerCenter]
  ring

theorem fingerFrame_one (z : ℂ) :
    fingerFrame 1 z = ⟨(z.re - 2 * z.im) / 12, (z.im - 2 * z.re) / 12⟩ := by
  apply Complex.ext <;> simp [fingerFrame, fingerCenter]

theorem fingerFrame_two (z : ℂ) : fingerFrame 2 z = ⟨1 / 2 + z.re / 4, -(1 / 2) - z.im / 4⟩ := by
  apply Complex.ext <;> simp [fingerFrame, fingerCenter] <;> ring

theorem fingerFrame_apply_zero (p : Fin 3) : fingerFrame p 0 = fingerCenter p := by
  unfold fingerFrame
  split_ifs <;> apply Complex.ext <;> simp

theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * I :=
    funext fun x => by apply Complex.ext <;> simp
  rw [h]
  exact (continuous_ofReal.comp hf).add ((continuous_ofReal.comp hg).mul continuous_const)

/-- The frame at a crossing, as a homeomorphism of the plane. -/
noncomputable def fingerFrameHomeomorph (p : Fin 3) : ℂ ≃ₜ ℂ where
  toFun := fingerFrame p
  invFun w := if p = 1 then
      ⟨-4 * (w.re - (fingerCenter p).re) - 8 * (w.im - (fingerCenter p).im),
        -4 * (w.im - (fingerCenter p).im) - 8 * (w.re - (fingerCenter p).re)⟩
    else ⟨4 * (w.re - (fingerCenter p).re), -(4 * (w.im - (fingerCenter p).im))⟩
  left_inv z := by
    by_cases hp : p = 1
    · apply Complex.ext <;> simp [fingerFrame, hp] <;> ring
    · apply Complex.ext <;> simp [fingerFrame, hp] <;> ring
  right_inv w := by
    by_cases hp : p = 1
    · apply Complex.ext <;> simp [fingerFrame, hp] <;> ring
    · apply Complex.ext <;> simp [fingerFrame, hp]
      ring
  continuous_toFun := by
    unfold fingerFrame
    by_cases hp : p = 1
    · simp only [hp, if_true]
      exact continuous_const.add (continuous_complex_mk (by fun_prop) (by fun_prop))
    · simp only [hp, if_false]
      exact continuous_const.add (continuous_complex_mk (by fun_prop) (by fun_prop))
  continuous_invFun := by
    by_cases hp : p = 1
    · simp only [hp, if_true]
      exact continuous_complex_mk (by fun_prop) (by fun_prop)
    · simp only [hp, if_false]
      exact continuous_complex_mk (by fun_prop) (by fun_prop)

/-- The frames map the unit disc into the unit disc. -/
theorem norm_fingerFrame_lt (p : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) : ‖fingerFrame p z‖ < 1 := by
  have h1 : z.re * z.re + z.im * z.im < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have key : ∀ w : ℂ, w.re * w.re + w.im * w.im < 1 → ‖w‖ < 1 := by
    intro w hw
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    by_contra h'
    nlinarith [norm_nonneg w, not_lt.1 h']
  apply key
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by
    revert p
    decide
  · rw [fingerFrame_zero]
    simp only
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1), sq_nonneg (z.re + 1),
      sq_nonneg (z.im + 1)]
  · rw [fingerFrame_one]
    simp only
    nlinarith [sq_nonneg (z.re + z.im), sq_nonneg (z.re - z.im)]
  · rw [fingerFrame_two]
    simp only
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1), sq_nonneg (z.re + 1),
      sq_nonneg (z.im + 1)]

/-- In the frame at a crossing the lower circle is the real axis and the upper circle is the
imaginary axis. -/
theorem onFinger_fingerFrame_iff (p : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) :
    (OnFinger (fingerFrame p z).re (fingerFrame p z).im ↔ z.im = 0) ∧
      (OnFinger (fingerFrame p z).im (fingerFrame p z).re ↔ z.re = 0) := by
  have hpi := Real.pi_gt_three
  obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by
    revert p
    decide
  · rw [fingerFrame_zero]
    simp only
    have e1 : fingerAngle (-(1 / 2) + z.re / 4) = 1 / 2 :=
      fingerAngle_of_ge (by linarith) (by linarith)
    have e2 : fingerAngle (1 / 2 - z.im / 4) = -(1 / 2) :=
      fingerAngle_of_le (by linarith) (by linarith)
    rw [onFinger_iff_of_abs_lt (by rw [e1, abs_lt]; constructor <;> linarith),
      onFinger_iff_of_abs_lt (by rw [e2, abs_lt]; constructor <;> linarith), e1, e2]
    constructor <;> constructor <;> intro h <;> linarith
  · rw [fingerFrame_one]
    simp only
    have e1 : fingerAngle ((z.re - 2 * z.im) / 12) = -(2 * ((z.re - 2 * z.im) / 12)) :=
      fingerAngle_of_abs_le_quarter (abs_le.2 ⟨by linarith, by linarith⟩)
    have e2 : fingerAngle ((z.im - 2 * z.re) / 12) = -(2 * ((z.im - 2 * z.re) / 12)) :=
      fingerAngle_of_abs_le_quarter (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [onFinger_iff_of_abs_lt (by rw [e1, abs_lt]; constructor <;> linarith),
      onFinger_iff_of_abs_lt (by rw [e2, abs_lt]; constructor <;> linarith), e1, e2]
    constructor <;> constructor <;> intro h <;> linarith
  · rw [fingerFrame_two]
    simp only
    have e1 : fingerAngle (1 / 2 + z.re / 4) = -(1 / 2) :=
      fingerAngle_of_le (by linarith) (by linarith)
    have e2 : fingerAngle (-(1 / 2) - z.im / 4) = 1 / 2 :=
      fingerAngle_of_ge (by linarith) (by linarith)
    rw [onFinger_iff_of_abs_lt (by rw [e1, abs_lt]; constructor <;> linarith),
      onFinger_iff_of_abs_lt (by rw [e2, abs_lt]; constructor <;> linarith), e1, e2]
    constructor <;> constructor <;> intro h <;> linarith

/-! ### The four quarters of the unit disc -/

theorem quarter_zero_iff (z : ℂ) : (0 < (z * (-I) ^ (0 : ZMod 4).val).re ∧
    0 < (z * (-I) ^ (0 : ZMod 4).val).im) ↔ 0 < z.re ∧ 0 < z.im := by
  simp

theorem quarter_one_iff (z : ℂ) : (0 < (z * (-I) ^ (1 : ZMod 4).val).re ∧
    0 < (z * (-I) ^ (1 : ZMod 4).val).im) ↔ z.re < 0 ∧ 0 < z.im := by
  have h : (1 : ZMod 4).val = 1 := rfl
  simp [h, and_comm]

theorem quarter_two_iff (z : ℂ) : (0 < (z * (-I) ^ (2 : ZMod 4).val).re ∧
    0 < (z * (-I) ^ (2 : ZMod 4).val).im) ↔ z.re < 0 ∧ z.im < 0 := by
  have h : (2 : ZMod 4).val = 2 := rfl
  simp [h, pow_two]

theorem quarter_three_iff (z : ℂ) : (0 < (z * (-I) ^ (3 : ZMod 4).val).re ∧
    0 < (z * (-I) ^ (3 : ZMod 4).val).im) ↔ 0 < z.re ∧ z.im < 0 := by
  have h : (3 : ZMod 4).val = 3 := rfl
  simp [h, pow_succ, and_comm]

/-- The quarters of the charts at the corners of the octagon lie in the large region. -/
theorem exists_fingerBig_fingerFrame {d : Fin 3 × ZMod 4} (hd : d ∈ fingerBase) {z : ℂ}
    (hz : ‖z‖ < 1) (hre : 0 < (z * (-I) ^ d.2.val).re) (him : 0 < (z * (-I) ^ d.2.val).im) :
    ∃ m n : ℤ, FingerBig ((fingerFrame d.1 z).re + m * (2 * Real.pi))
      ((fingerFrame d.1 z).im + n * (2 * Real.pi)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  simp only [fingerBase, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- (0, 1)
    obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 ⟨hre, him⟩
    refine ⟨1, 1, Or.inl ?_⟩
    simp only [fingerFrame_zero, Int.cast_one, one_mul]
    rw [fingerAngle_add_two_pi, fingerAngle_of_ge (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (0, 2)
    obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 ⟨hre, him⟩
    refine ⟨1, 0, Or.inl ?_⟩
    simp only [fingerFrame_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
    rw [fingerAngle_add_two_pi, fingerAngle_of_ge (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (0, 3)
    obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 ⟨hre, him⟩
    refine ⟨0, 0, Or.inr (Or.inl ?_)⟩
    simp only [fingerFrame_zero, Int.cast_zero, zero_mul, add_zero]
    rw [fingerAngle_of_le (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (1, 0)
    obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 ⟨hre, him⟩
    refine ⟨1, 1, Or.inr (Or.inr (Or.inr ?_))⟩
    simp only [fingerFrame_one, Int.cast_one, one_mul]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (1, 2)
    obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 ⟨hre, him⟩
    refine ⟨0, 0, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [fingerFrame_one, Int.cast_zero, zero_mul, add_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (2, 0)
    obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 ⟨hre, him⟩
    refine ⟨0, 1, Or.inl ?_⟩
    simp only [fingerFrame_two, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
    rw [fingerAngle_of_le (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (2, 1)
    obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 ⟨hre, him⟩
    refine ⟨1, 1, Or.inr (Or.inl ?_)⟩
    simp only [fingerFrame_two, Int.cast_one, one_mul]
    rw [fingerAngle_add_two_pi, fingerAngle_of_ge (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (2, 3)
    obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 ⟨hre, him⟩
    refine ⟨0, 0, Or.inl ?_⟩
    simp only [fingerFrame_two, Int.cast_zero, zero_mul, add_zero]
    rw [fingerAngle_of_le (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The quarters of the charts at the other four corners lie in the two bigons: two of them in
each bigon. -/
theorem fingerBigon_fingerFrame {d : Fin 3 × ZMod 4} {z : ℂ} (hz : ‖z‖ < 1)
    (hre : 0 < (z * (-I) ^ d.2.val).re) (him : 0 < (z * (-I) ^ d.2.val).im) :
    (d = (1, 3) ∨ d = (2, 2) → FingerBigon (fingerFrame d.1 z).re (fingerFrame d.1 z).im) ∧
      (d = (0, 0) ∨ d = (1, 1) → FingerBigon (fingerFrame d.1 z).im (fingerFrame d.1 z).re) := by
  obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  constructor
  · rintro (rfl | rfl)
    · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 ⟨hre, him⟩
      simp only [fingerFrame_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 ⟨hre, him⟩
      simp only [fingerFrame_two]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro (rfl | rfl)
    · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 ⟨hre, him⟩
      simp only [fingerFrame_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 ⟨hre, him⟩
      simp only [fingerFrame_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The crossing points of the finger diagram on the torus -/

theorem norm_lt_one_of_abs_add_abs_lt {z : ℂ} (h : |z.re| + |z.im| < 1) : ‖z‖ < 1 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans_lt h

/-- The three crossing points are distinct. -/
theorem injective_cliffordPoint_fingerCenter :
    Function.Injective fun p : Fin 3 => cliffordPoint (fingerCenter p) := by
  intro p q h
  have hpi := Real.pi_gt_three
  have hp : ((p : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ p.2
  have hq : ((q : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ q.2
  have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ ((q : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : fingerCenter p = fingerCenter q := by
    refine eq_of_cliffordPoint_eq h ?_ ?_
    · simp only [fingerCenter]
      rw [abs_lt]
      constructor <;> linarith
    · simp only [fingerCenter]
      rw [abs_lt]
      constructor <;> linarith
  have h2 := congrArg Complex.re h1
  simp only [fingerCenter] at h2
  have h3 : ((p : ℕ) : ℝ) = ((q : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h3)

/-- The points of the torus on both circles of the finger diagram are the three crossing
points. -/
theorem onFinger_and_onFinger_iff_exists (z : ℂ) :
    OnFinger z.re z.im ∧ OnFinger z.im z.re ↔
      ∃ p : Fin 3, cliffordPoint (fingerCenter p) = cliffordPoint z := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    obtain ⟨x, k, hx, hk⟩ := exists_abs_le_pi_add_int_mul z.re
    obtain ⟨y, l, hy, hl⟩ := exists_abs_le_pi_add_int_mul z.im
    rw [hk, hl, onFinger_add_iff, onFinger_add_iff, onFinger_and_onFinger_iff hx hy] at h
    have key : ∀ p : Fin 3, (fingerCenter p).re = x → (fingerCenter p).im = y →
        cliffordPoint (fingerCenter p) = cliffordPoint z := fun p h1 h2 =>
      cliffordPoint_eq_of ⟨-k, by rw [h1, hk]; push_cast; ring⟩
        ⟨-l, by rw [h2, hl]; push_cast; ring⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, key 0 (by rw [fingerCenter_zero, h1]) (by rw [fingerCenter_zero, h2])⟩
    · exact ⟨1, key 1 (by rw [fingerCenter_one, h1]; rfl) (by rw [fingerCenter_one, h2]; rfl)⟩
    · exact ⟨2, key 2 (by rw [fingerCenter_two, h1]) (by rw [fingerCenter_two, h2])⟩
  · rintro ⟨p, hp⟩
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := cliffordPoint_eq_iff.1 hp
    have h1 : OnFinger (fingerCenter p).re (fingerCenter p).im ∧
        OnFinger (fingerCenter p).im (fingerCenter p).re := by
      obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
      · rw [fingerCenter_zero]
        exact (onFinger_and_onFinger_iff (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)).2 (Or.inl ⟨rfl, rfl⟩)
      · rw [fingerCenter_one]
        exact (onFinger_and_onFinger_iff (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
          (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [fingerCenter_two]
        exact (onFinger_and_onFinger_iff (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [hk, hl, onFinger_add_iff, onFinger_add_iff] at h1
    exact h1

/-! ### The regions of the finger diagram on the torus -/

section FingerRegions

variable {C : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The basepoint of the finger diagram lies in the large region. -/
theorem fingerBig_pi_pi : FingerBig Real.pi Real.pi := by
  have hpi := Real.pi_gt_three
  have h : fingerAngle Real.pi = 0 := by
    rw [fingerAngle_of_abs_le (by rw [abs_of_pos Real.pi_pos]),
      fingerBump_eq_zero (by rw [abs_of_pos Real.pi_pos]; linarith)]
  exact Or.inl ⟨by linarith, by linarith, by rw [h]; linarith, by rw [h]; linarith⟩

theorem cliffordPoint_pi_mem_fingerBig_image :
    cliffordPoint (Real.pi + Real.pi * I) ∈ cliffordPoint '' {z : ℂ | FingerBig z.re z.im} :=
  ⟨_, by simpa using fingerBig_pi_pi, rfl⟩

/-- The image of the lifts of the large region lies in one region of the torus. -/
theorem fingerBig_image_subset_connectedComponentIn
    (hC : ∀ z : ℂ, cliffordPoint z ∈ C ↔ ¬ FingerOff z.re z.im)
    {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ cliffordPoint '' {z : ℂ | FingerBig z.re z.im}) :
    cliffordPoint '' {z : ℂ | FingerBig z.re z.im} ⊆ connectedComponentIn
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \ C)
      y :=
  (isPreconnected_setOf_fingerBig.image _
    continuous_cliffordPoint.continuousOn).subset_connectedComponentIn hy (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨cliffordPoint_mem z, fun h => (hC z).1 h (FingerBig.fingerOff hz)⟩)

/-- Each of the two bigons of the finger diagram is a region of the torus, it is an open disc,
and it does not contain the basepoint. -/
theorem fingerBigon_region {f g : ℂ → ℝ}
    (hfg : (∀ z, f z = z.re ∧ g z = z.im) ∨ ∀ z, f z = z.im ∧ g z = z.re)
    (hC : ∀ z : ℂ, cliffordPoint z ∈ C ↔ ¬ FingerOff z.re z.im) :
    (cliffordPoint '' {z : ℂ | FingerBigon (f z) (g z)}).Nonempty ∧
      (∀ y ∈ cliffordPoint '' {z : ℂ | FingerBigon (f z) (g z)}, connectedComponentIn
        (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
          {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
            C) y = cliffordPoint '' {z : ℂ | FingerBigon (f z) (g z)}) ∧
      Nonempty (↥(cliffordPoint '' {z : ℂ | FingerBigon (f z) (g z)}) ≃ₜ
        ↥(Metric.ball (0 : ℂ) 1)) ∧
      cliffordPoint (Real.pi + Real.pi * I) ∉
        cliffordPoint '' {z : ℂ | FingerBigon (f z) (g z)} := by
  have hpi := Real.pi_gt_three
  have hsum : ∀ z, |z.re| + |z.im| = |f z| + |g z| := by
    intro z
    rcases hfg with h | h
    · rw [(h z).1, (h z).2]
    · rw [(h z).1, (h z).2, add_comm]
  have hoff : ∀ z, FingerOff z.re z.im ↔ FingerOff (f z) (g z) := by
    intro z
    rcases hfg with h | h
    · rw [(h z).1, (h z).2]
    · rw [(h z).1, (h z).2, fingerOff_comm]
  have hcont : Continuous f ∧ Continuous g := by
    rcases hfg with h | h
    · rw [show f = Complex.re from funext fun z => (h z).1,
        show g = Complex.im from funext fun z => (h z).2]
      exact ⟨continuous_re, continuous_im⟩
    · rw [show f = Complex.im from funext fun z => (h z).1,
        show g = Complex.re from funext fun z => (h z).2]
      exact ⟨continuous_im, continuous_re⟩
  have hQ : IsOpen {z : ℂ | FingerBigon (f z) (g z)} ∧
      Convex ℝ {z : ℂ | FingerBigon (f z) (g z)} := by
    rcases hfg with h | h
    · have h1 := isOpen_and_convex_setOf_four_lt 1 0 (1 / 2) 0 (-1) (1 / 2) (-2) (-1) 0 1 2 0
      have h2 : {z : ℂ | FingerBigon (f z) (g z)} = {z : ℂ | 1 * z.re + 0 * z.im < 1 / 2 ∧
          0 * z.re + -1 * z.im < 1 / 2 ∧ -2 * z.re + -1 * z.im < 0 ∧
          1 * z.re + 2 * z.im < 0} := by
        ext z
        simp only [mem_ofPred_eq, FingerBigon, (h z).1, (h z).2]
        constructor <;> rintro ⟨k1, k2, k3, k4⟩ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [h2]
      exact h1
    · have h1 := isOpen_and_convex_setOf_four_lt 0 1 (1 / 2) (-1) 0 (1 / 2) (-1) (-2) 0 2 1 0
      have h2 : {z : ℂ | FingerBigon (f z) (g z)} = {z : ℂ | 0 * z.re + 1 * z.im < 1 / 2 ∧
          -1 * z.re + 0 * z.im < 1 / 2 ∧ -1 * z.re + -2 * z.im < 0 ∧
          2 * z.re + 1 * z.im < 0} := by
        ext z
        simp only [mem_ofPred_eq, FingerBigon, (h z).1, (h z).2]
        constructor <;> rintro ⟨k1, k2, k3, k4⟩ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [h2]
      exact h1
  have hQb : {z : ℂ | FingerBigon (f z) (g z)} ⊆ Metric.ball 0 1 := by
    rintro z ⟨k1, k2, k3, k4⟩
    rw [mem_ball_zero_iff]
    refine norm_lt_one_of_abs_add_abs_lt ?_
    rw [hsum, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  have hne : {z : ℂ | FingerBigon (f z) (g z)}.Nonempty := by
    rcases hfg with h | h
    · refine ⟨⟨1 / 4, -(1 / 4)⟩, ?_⟩
      simp only [mem_ofPred_eq, FingerBigon, (h _).1, (h _).2]
      norm_num
    · refine ⟨⟨-(1 / 4), 1 / 4⟩, ?_⟩
      simp only [mem_ofPred_eq, FingerBigon, (h _).1, (h _).2]
      norm_num
  have hK : IsCompact {z : ℂ | f z ≤ 1 / 2 ∧ -(1 / 2) ≤ g z ∧ -(2 * f z) ≤ g z ∧
      f z ≤ -(2 * g z)} := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ ?_
    · exact (isClosed_le hcont.1 continuous_const).inter
        ((isClosed_le continuous_const hcont.2).inter
          ((isClosed_le (continuous_const.mul hcont.1).neg hcont.2).inter
            (isClosed_le hcont.1 (continuous_const.mul hcont.2).neg)))
    · rintro z ⟨k1, k2, k3, k4⟩
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [hsum, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
  refine ⟨hne.image _, fun y hy => ?_, ?_, ?_⟩
  · refine connectedComponentIn_cliffordPoint_image hQ.1 hQ.2.isPreconnected hQb hK ?_ ?_ ?_ hy
    · rintro z ⟨k1, k2, k3, k4⟩
      exact ⟨k1.le, k2.le, k3.le, k4.le⟩
    · intro z hz h
      exact (hC z).1 h ((hoff z).2 (FingerBigon.fingerOff hz))
    · rintro z ⟨k1, k2, k3, k4⟩ hz
      refine (hC z).2 fun h => ?_
      have h1 := (hoff z).1 h
      rcases onFinger_of_not_fingerBigon k1 k2 k3 k4 hz with h2 | h2
      · exact h1.1 h2
      · exact h1.2 h2
  · exact nonempty_homeomorph_cliffordPoint_image hQ.1 hQ.2 hne hQb
  · rintro ⟨z, ⟨k1, k2, k3, k4⟩, hz⟩
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := cliffordPoint_eq_iff.1 hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hk hl
    have hz1 : |z.re| + |z.im| < 1 := by
      rw [hsum, abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
    have hz2 : |z.re| < 1 := by linarith [abs_nonneg z.im]
    obtain ⟨h1, h2⟩ := abs_lt.1 hz2
    rcases le_or_gt k (-1) with hk' | hk'
    · have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
      nlinarith
    · have h3 : (0 : ℝ) ≤ k := by exact_mod_cast Int.lt_add_one_iff.1 (by linarith)
      nlinarith

/-- Every point of the torus off the circles lies in the large region or in a bigon. -/
theorem mem_fingerBig_image_or_bigon
    (hC : ∀ z : ℂ, cliffordPoint z ∈ C ↔ ¬ FingerOff z.re z.im)
    {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \ C) :
    y ∈ cliffordPoint '' {z : ℂ | FingerBig z.re z.im} ∨
      y ∈ cliffordPoint '' {z : ℂ | FingerBigon z.re z.im} ∨
      y ∈ cliffordPoint '' {z : ℂ | FingerBigon z.im z.re} := by
  obtain ⟨z, hx, hy', rfl⟩ := exists_cliffordPoint_eq_of_abs_le hy.1
  have hoff : FingerOff z.re z.im := by
    by_contra h
    exact hy.2 ((hC z).2 h)
  rcases exists_fingerBig_or_bigon hx hy' hoff with ⟨m, n, h⟩ | h | h
  · exact Or.inl ⟨⟨z.re + m * (2 * Real.pi), z.im + n * (2 * Real.pi)⟩, h,
      cliffordPoint_eq_of ⟨m, rfl⟩ ⟨n, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
  · exact Or.inr (Or.inr ⟨z, h, rfl⟩)

end FingerRegions

/-! ### The arcs of the finger diagram -/

/-- The map `g` of the unit square to the angle plane lifts an arc of the finger diagram with its
push-off curves. The arc `g t 0` leaves the crossing `p` along the end `j` of its frame and
arrives at the crossing `q` along the end `l`; it lies on the circles and meets no crossing in
between. The curves `g t s` with `0 < s ≤ 1` lie off the circles, start in the quarter `j` at
`p` and end in the quarter `l - 1` at `q`. -/
def IsFrameArc (p : Fin 3) (j : ZMod 4) (q : Fin 3) (l : ZMod 4) (g : ℝ → ℝ → ℂ) : Prop :=
  Continuous (Function.uncurry g) ∧
  cliffordPoint (g 0 0) = cliffordPoint (fingerCenter p) ∧
  cliffordPoint (g 1 0) = cliffordPoint (fingerCenter q) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, (OnFinger (g t 0).re (g t 0).im ∨ OnFinger (g t 0).im (g t 0).re) ∧
    ¬ (OnFinger (g t 0).re (g t 0).im ∧ OnFinger (g t 0).im (g t 0).re)) ∧
  (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
    cliffordPoint (g t 0) = cliffordPoint (fingerFrame p (r * I ^ j.val))) ∧
  (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
    cliffordPoint (g t 0) = cliffordPoint (fingerFrame q (r * I ^ l.val))) ∧
  ∀ s ∈ Ioc (0 : ℝ) 1,
    (∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ j.val).re ∧ 0 < (z * (-I) ^ j.val).im) ∧
      cliffordPoint (fingerFrame p z) = cliffordPoint (g 0 s)) ∧
    (∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ (l - 1).val).re ∧
        0 < (z * (-I) ^ (l - 1).val).im) ∧
      cliffordPoint (fingerFrame q z) = cliffordPoint (g 1 s)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, FingerOff (g t s).re (g t s).im

/-! #### The two symmetries of the finger diagram -/

theorem cliffordPoint_neg_eq {z z' : ℂ} (h : cliffordPoint z = cliffordPoint z') :
    cliffordPoint (-z) = cliffordPoint (-z') := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := cliffordPoint_eq_iff.1 h
  exact cliffordPoint_eq_of ⟨-k, by simp only [neg_re, hk]; push_cast; ring⟩
    ⟨-l, by simp only [neg_im, hl]; push_cast; ring⟩

theorem fingerCenter_rev (p : Fin 3) : fingerCenter p.rev = -fingerCenter p := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · change fingerCenter 2 = -fingerCenter 0
    rw [fingerCenter_zero, fingerCenter_two]
    apply Complex.ext <;> simp
  · change fingerCenter 1 = -fingerCenter 1
    rw [fingerCenter_one, neg_zero]
  · change fingerCenter 0 = -fingerCenter 2
    rw [fingerCenter_zero, fingerCenter_two]
    apply Complex.ext <;> simp

theorem fingerFrame_rev_neg (p : Fin 3) (z : ℂ) : fingerFrame p.rev (-z) = -fingerFrame p z := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · change fingerFrame 2 (-z) = -fingerFrame 0 z
    rw [fingerFrame_zero, fingerFrame_two]
    apply Complex.ext <;> simp <;> ring
  · change fingerFrame 1 (-z) = -fingerFrame 1 z
    rw [fingerFrame_one, fingerFrame_one]
    apply Complex.ext <;> simp <;> ring
  · change fingerFrame 0 (-z) = -fingerFrame 2 z
    rw [fingerFrame_zero, fingerFrame_two]
    apply Complex.ext <;> simp <;> ring

/-- The half-turn of the angle plane about the middle crossing carries arcs of the finger
diagram to arcs. -/
theorem IsFrameArc.neg {p q : Fin 3} {j l : ZMod 4} {g : ℝ → ℝ → ℂ} (h : IsFrameArc p j q l g) :
    IsFrameArc p.rev (j + 2) q.rev (l + 2) fun t s => -g t s := by
  obtain ⟨h1, h2, h3, h4, ⟨ε₁, hε₁, h5⟩, ⟨ε₂, hε₂, h6⟩, h7⟩ := h
  have hI : ∀ (k : ZMod 4) (r : ℝ), (r : ℂ) * I ^ (k + 2).val = -((r : ℂ) * I ^ k.val) := by
    intro k r
    rw [pow_val_add_of_pow_four I_pow_four, show (2 : ZMod 4).val = 2 from rfl, I_sq]
    ring
  have hq : ∀ (k : ZMod 4) (z : ℂ), -z * (-I) ^ (k + 2).val = z * (-I) ^ k.val := by
    intro k z
    rw [pow_val_add_of_pow_four (by rw [neg_pow, I_pow_four]; norm_num),
      show (2 : ZMod 4).val = 2 from rfl, neg_sq, I_sq]
    ring
  refine ⟨h1.neg, ?_, ?_, fun t ht => ?_, ⟨ε₁, hε₁, fun t ht => ?_⟩,
    ⟨ε₂, hε₂, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · rw [fingerCenter_rev]
    exact cliffordPoint_neg_eq h2
  · rw [fingerCenter_rev]
    exact cliffordPoint_neg_eq h3
  · simp only [neg_re, neg_im, onFinger_neg_iff]
    exact h4 t ht
  · obtain ⟨r, hr, h⟩ := h5 t ht
    refine ⟨r, hr, ?_⟩
    rw [hI, fingerFrame_rev_neg]
    exact cliffordPoint_neg_eq h
  · obtain ⟨r, hr, h⟩ := h6 t ht
    refine ⟨r, hr, ?_⟩
    rw [hI, fingerFrame_rev_neg]
    exact cliffordPoint_neg_eq h
  · obtain ⟨z, ⟨hz, hre, him⟩, h⟩ := (h7 s hs).1
    refine ⟨-z, ⟨by rwa [norm_neg], ?_, ?_⟩, ?_⟩
    · rw [hq]
      exact hre
    · rw [hq]
      exact him
    · rw [fingerFrame_rev_neg]
      exact cliffordPoint_neg_eq h
  · obtain ⟨z, ⟨hz, hre, him⟩, h⟩ := (h7 s hs).2.1
    have e : l + 2 - 1 = l - 1 + 2 := by ring
    refine ⟨-z, ⟨by rwa [norm_neg], ?_, ?_⟩, ?_⟩
    · rw [e, hq]
      exact hre
    · rw [e, hq]
      exact him
    · rw [fingerFrame_rev_neg]
      exact cliffordPoint_neg_eq h
  · simp only [neg_re, neg_im, fingerOff_neg_iff]
    exact (h7 s hs).2.2 t ht

/-- The exchange of the two angles. -/
def angleSwap (z : ℂ) : ℂ := ⟨z.im, z.re⟩

/-- The exchange of the two angles, read in the frames at the crossing `p` and at its mirror
image. -/
def fingerFlip (p : Fin 3) (z : ℂ) : ℂ := if p = 1 then ⟨z.im, z.re⟩ else ⟨-z.im, -z.re⟩

/-- The action of the exchange of the two angles on the ends at the crossing `p`. -/
def fingerFlipEnd (p : Fin 3) (j : ZMod 4) : ZMod 4 := if p = 1 then 1 - j else 3 - j

theorem continuous_angleSwap : Continuous angleSwap :=
  continuous_complex_mk continuous_im continuous_re

theorem cliffordPoint_angleSwap_eq {z z' : ℂ} (h : cliffordPoint z = cliffordPoint z') :
    cliffordPoint (angleSwap z) = cliffordPoint (angleSwap z') := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := cliffordPoint_eq_iff.1 h
  exact cliffordPoint_eq_of ⟨l, hl⟩ ⟨k, hk⟩

theorem angleSwap_fingerCenter (p : Fin 3) : angleSwap (fingerCenter p) = fingerCenter p.rev := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · change angleSwap (fingerCenter 0) = fingerCenter 2
    rw [fingerCenter_zero, fingerCenter_two]
    rfl
  · change angleSwap (fingerCenter 1) = fingerCenter 1
    rw [fingerCenter_one]
    rfl
  · change angleSwap (fingerCenter 2) = fingerCenter 0
    rw [fingerCenter_zero, fingerCenter_two]
    rfl

theorem angleSwap_fingerFrame (p : Fin 3) (z : ℂ) :
    angleSwap (fingerFrame p z) = fingerFrame p.rev (fingerFlip p z) := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · change angleSwap (fingerFrame 0 z) = fingerFrame 2 (fingerFlip 0 z)
    rw [fingerFrame_zero, fingerFrame_two]
    apply Complex.ext <;> simp [angleSwap, fingerFlip] <;> ring
  · change angleSwap (fingerFrame 1 z) = fingerFrame 1 (fingerFlip 1 z)
    rw [fingerFrame_one, fingerFrame_one]
    apply Complex.ext <;> simp [angleSwap, fingerFlip]
  · change angleSwap (fingerFrame 2 z) = fingerFrame 0 (fingerFlip 2 z)
    rw [fingerFrame_zero, fingerFrame_two]
    apply Complex.ext <;> simp [angleSwap, fingerFlip] <;> ring

theorem norm_fingerFlip (p : Fin 3) (z : ℂ) : ‖fingerFlip p z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  unfold fingerFlip
  split_ifs <;> simp only [normSq_apply] <;> ring

/-- The four ends of a frame. -/
theorem ofReal_mul_I_pow_val (r : ℝ) :
    ((r : ℂ) * I ^ (0 : ZMod 4).val = ⟨r, 0⟩ ∧ (r : ℂ) * I ^ (1 : ZMod 4).val = ⟨0, r⟩) ∧
      (r : ℂ) * I ^ (2 : ZMod 4).val = ⟨-r, 0⟩ ∧ (r : ℂ) * I ^ (3 : ZMod 4).val = ⟨0, -r⟩ := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [h1]
  · apply Complex.ext <;> simp [h2]
  · apply Complex.ext <;> simp [h3, pow_succ]

theorem fingerFlip_mul_I_pow (p : Fin 3) (j : ZMod 4) (r : ℝ) :
    fingerFlip p (r * I ^ j.val) = r * I ^ (fingerFlipEnd p j).val := by
  obtain ⟨⟨e0, e1⟩, e2, e3⟩ := ofReal_mul_I_pow_val r
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j <;>
    by_cases hp : p = 1
  · rw [show fingerFlipEnd p 0 = 1 by rw [fingerFlipEnd, if_pos hp]; decide, e0, e1, fingerFlip,
      if_pos hp]
  · rw [show fingerFlipEnd p 0 = 3 by rw [fingerFlipEnd, if_neg hp]; decide, e0, e3, fingerFlip,
      if_neg hp]
    simp
  · rw [show fingerFlipEnd p 1 = 0 by rw [fingerFlipEnd, if_pos hp]; decide, e0, e1, fingerFlip,
      if_pos hp]
  · rw [show fingerFlipEnd p 1 = 2 by rw [fingerFlipEnd, if_neg hp]; decide, e1, e2, fingerFlip,
      if_neg hp]
    simp
  · rw [show fingerFlipEnd p 2 = 3 by rw [fingerFlipEnd, if_pos hp]; decide, e2, e3, fingerFlip,
      if_pos hp]
  · rw [show fingerFlipEnd p 2 = 1 by rw [fingerFlipEnd, if_neg hp]; decide, e2, e1, fingerFlip,
      if_neg hp]
    simp
  · rw [show fingerFlipEnd p 3 = 2 by rw [fingerFlipEnd, if_pos hp]; decide, e3, e2, fingerFlip,
      if_pos hp]
  · rw [show fingerFlipEnd p 3 = 0 by rw [fingerFlipEnd, if_neg hp]; decide, e3, e0, fingerFlip,
      if_neg hp]
    simp

theorem quarter_fingerFlip (p : Fin 3) (k : ZMod 4) {z : ℂ}
    (h : 0 < (z * (-I) ^ k.val).re ∧ 0 < (z * (-I) ^ k.val).im) :
    0 < (fingerFlip p z * (-I) ^ (fingerFlipEnd p (k + 1)).val).re ∧
      0 < (fingerFlip p z * (-I) ^ (fingerFlipEnd p (k + 1)).val).im := by
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k <;>
    by_cases hp : p = 1
  · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 h
    rw [show fingerFlipEnd p (0 + 1) = 0 by rw [fingerFlipEnd, if_pos hp]; decide,
      quarter_zero_iff, fingerFlip, if_pos hp]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 h
    rw [show fingerFlipEnd p (0 + 1) = 2 by rw [fingerFlipEnd, if_neg hp]; decide,
      quarter_two_iff, fingerFlip, if_neg hp]
    exact ⟨neg_lt_zero.2 h2, neg_lt_zero.2 h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 h
    rw [show fingerFlipEnd p (1 + 1) = 3 by rw [fingerFlipEnd, if_pos hp]; decide,
      quarter_three_iff, fingerFlip, if_pos hp]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 h
    rw [show fingerFlipEnd p (1 + 1) = 1 by rw [fingerFlipEnd, if_neg hp]; decide,
      quarter_one_iff, fingerFlip, if_neg hp]
    exact ⟨neg_lt_zero.2 h2, neg_pos.2 h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 h
    rw [show fingerFlipEnd p (2 + 1) = 2 by rw [fingerFlipEnd, if_pos hp]; decide,
      quarter_two_iff, fingerFlip, if_pos hp]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 h
    rw [show fingerFlipEnd p (2 + 1) = 0 by rw [fingerFlipEnd, if_neg hp]; decide,
      quarter_zero_iff, fingerFlip, if_neg hp]
    exact ⟨neg_pos.2 h2, neg_pos.2 h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 h
    rw [show fingerFlipEnd p (3 + 1) = 1 by rw [fingerFlipEnd, if_pos hp]; decide,
      quarter_one_iff, fingerFlip, if_pos hp]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 h
    rw [show fingerFlipEnd p (3 + 1) = 3 by rw [fingerFlipEnd, if_neg hp]; decide,
      quarter_three_iff, fingerFlip, if_neg hp]
    exact ⟨neg_pos.2 h2, neg_lt_zero.2 h1⟩

/-- The exchange of the two angles carries an arc of the finger diagram to an arc run in the
opposite direction: it reverses the orientation of the torus, so that the push-off curves stay
on the left only after the arc is reversed. -/
theorem IsFrameArc.swap {p q : Fin 3} {j l : ZMod 4} {g : ℝ → ℝ → ℂ} (h : IsFrameArc p j q l g) :
    IsFrameArc q.rev (fingerFlipEnd q l) p.rev (fingerFlipEnd p j)
      fun t s => angleSwap (g (1 - t) s) := by
  obtain ⟨h1, h2, h3, h4, ⟨ε₁, hε₁, h5⟩, ⟨ε₂, hε₂, h6⟩, h7⟩ := h
  have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_, ?_, fun t ht => ?_, ⟨ε₂, hε₂, fun t ht => ?_⟩,
    ⟨ε₁, hε₁, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · have h8 : Continuous fun x : ℝ × ℝ => ((1 - x.1, x.2) : ℝ × ℝ) := by fun_prop
    exact continuous_angleSwap.comp (h1.comp h8)
  · simp only [sub_zero]
    rw [← angleSwap_fingerCenter]
    exact cliffordPoint_angleSwap_eq h3
  · simp only [sub_self]
    rw [← angleSwap_fingerCenter]
    exact cliffordPoint_angleSwap_eq h2
  · have h8 := h4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨h8.1.symm, fun h9 => h8.2 h9.symm⟩
  · obtain ⟨r, hr, h⟩ := h6 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨r, hr, ?_⟩
    rw [← fingerFlip_mul_I_pow, ← angleSwap_fingerFrame]
    exact cliffordPoint_angleSwap_eq h
  · obtain ⟨r, hr, h⟩ := h5 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨r, hr, ?_⟩
    rw [← fingerFlip_mul_I_pow, ← angleSwap_fingerFrame]
    exact cliffordPoint_angleSwap_eq h
  · obtain ⟨z, ⟨hz, hq⟩, h⟩ := (h7 s hs).2.1
    have h8 := quarter_fingerFlip q (l - 1) hq
    rw [sub_add_cancel] at h8
    refine ⟨fingerFlip q z, ⟨by rwa [norm_fingerFlip], h8⟩, ?_⟩
    simp only [sub_zero]
    rw [← angleSwap_fingerFrame]
    exact cliffordPoint_angleSwap_eq h
  · obtain ⟨z, ⟨hz, hq⟩, h⟩ := (h7 s hs).1
    have h8 := quarter_fingerFlip p j hq
    have e : fingerFlipEnd p (j + 1) = fingerFlipEnd p j - 1 := by
      unfold fingerFlipEnd
      split_ifs <;> ring
    rw [e] at h8
    refine ⟨fingerFlip p z, ⟨by rwa [norm_fingerFlip], h8⟩, ?_⟩
    simp only [sub_self]
    rw [← angleSwap_fingerFrame]
    exact cliffordPoint_angleSwap_eq h
  · exact fingerOff_comm.1 ((h7 s hs).2.2 (1 - t) (hmem ht))

/-! #### Three arcs of the lower circle -/

/-- The arc of the lower circle from the middle crossing to the first one, pushed upwards. -/
noncomputable def fingerArcA (t s : ℝ) : ℂ :=
  ⟨-(t / 2) + s * t / 64, fingerAngle (-(t / 2)) + s / 16⟩

/-- The arc of the lower circle from the first crossing to the middle one, pushed into the
bigon. -/
noncomputable def fingerArcB (t s : ℝ) : ℂ :=
  ⟨(t - 1) / 2 + s * (-(7 / 16) + t * (3 / 8) - (t - 1) / 2),
    fingerAngle ((t - 1) / 2) + s * (7 / 16 - t * (3 / 8) - fingerAngle ((t - 1) / 2))⟩

/-- The long arc of the lower circle from the last crossing around the torus to the first one,
pushed downwards. -/
noncomputable def fingerArcC (t s : ℝ) : ℂ :=
  ⟨1 / 2 + t * (2 * Real.pi - 1) + s * (1 - 2 * t) / 64,
    fingerAngle (1 / 2 + t * (2 * Real.pi - 1)) + -(s / 16)⟩

theorem fingerArcA_zero (t : ℝ) : fingerArcA t 0 = ⟨-(t / 2), fingerAngle (-(t / 2))⟩ := by
  unfold fingerArcA
  congr 1 <;> ring

theorem fingerArcB_zero (t : ℝ) : fingerArcB t 0 = ⟨(t - 1) / 2, fingerAngle ((t - 1) / 2)⟩ := by
  unfold fingerArcB
  congr 1 <;> ring

theorem fingerArcC_zero (t : ℝ) : fingerArcC t 0 =
    ⟨1 / 2 + t * (2 * Real.pi - 1), fingerAngle (1 / 2 + t * (2 * Real.pi - 1))⟩ := by
  unfold fingerArcC
  congr 1 <;> ring

theorem fingerAngle_zero : fingerAngle 0 = 0 := by
  rw [fingerAngle_of_abs_le_quarter (by norm_num)]
  norm_num

theorem fingerAngle_neg_half : fingerAngle (-(1 / 2)) = 1 / 2 :=
  fingerAngle_of_ge (by norm_num) (by norm_num)

theorem fingerAngle_half : fingerAngle (1 / 2) = -(1 / 2) :=
  fingerAngle_of_le (by norm_num) (by norm_num)

theorem isFrameArc_fingerArcA : IsFrameArc 1 2 0 0 fingerArcA := by
  have hfa := continuous_fingerAngle
  refine ⟨?_, ?_, ?_, fun t ht => ?_, ⟨1 / 6, by norm_num, fun t ht => ?_⟩,
    ⟨1 / 2, by norm_num, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · exact continuous_complex_mk (f := fun x : ℝ × ℝ => -(x.1 / 2) + x.2 * x.1 / 64)
      (g := fun x : ℝ × ℝ => fingerAngle (-(x.1 / 2)) + x.2 / 16) (by fun_prop) (by fun_prop)
  · rw [fingerArcA_zero, fingerCenter_one]
    refine congrArg cliffordPoint (Complex.ext ?_ ?_)
    · change -((0 : ℝ) / 2) = 0
      norm_num
    · change fingerAngle (-((0 : ℝ) / 2)) = 0
      rw [zero_div, neg_zero, fingerAngle_zero]
  · rw [fingerArcA_zero, fingerCenter_zero]
    refine congrArg cliffordPoint (Complex.ext rfl ?_)
    change fingerAngle (-((1 : ℝ) / 2)) = 1 / 2
    exact fingerAngle_neg_half
  · rw [fingerArcA_zero]
    exact ⟨Or.inl (onFinger_self _), fun h => not_onFinger_fingerAngle
      (Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩) h.2⟩
  · refine ⟨6 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, congrArg cliffordPoint ?_⟩
    rw [fingerArcA_zero, (ofReal_mul_I_pow_val (6 * t)).2.1, fingerFrame_one,
      fingerAngle_of_abs_le_quarter (abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩)]
    refine Complex.ext ?_ ?_
    · change -(t / 2) = (-(6 * t) - 2 * 0) / 12
      ring
    · change -(2 * -(t / 2)) = (0 - 2 * -(6 * t)) / 12
      ring
  · refine ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, congrArg cliffordPoint ?_⟩
    rw [fingerArcA_zero, (ofReal_mul_I_pow_val (2 * (1 - t))).1.1, fingerFrame_zero,
      fingerAngle_of_ge (by linarith [ht.2]) (by linarith [ht.1])]
    refine Complex.ext ?_ ?_
    · change -(t / 2) = -(1 / 2) + 2 * (1 - t) / 4
      ring
    · change (1 : ℝ) / 2 = 1 / 2 - 0 / 4
      ring
  · refine ⟨⟨-(s / 2), -(s / 4)⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_two_iff _).2 ⟨?_, ?_⟩⟩, congrArg cliffordPoint ?_⟩
    · change |-(s / 2)| + |-(s / 4)| < 1
      rw [abs_neg, abs_neg, abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change -(s / 2) < 0
      linarith [hs.1]
    · change -(s / 4) < 0
      linarith [hs.1]
    · rw [fingerFrame_one]
      unfold fingerArcA
      refine Complex.ext ?_ ?_
      · change (-(s / 2) - 2 * -(s / 4)) / 12 = -((0 : ℝ) / 2) + s * 0 / 64
        ring
      · change (-(s / 4) - 2 * -(s / 2)) / 12 = fingerAngle (-((0 : ℝ) / 2)) + s / 16
        rw [zero_div, neg_zero, fingerAngle_zero]
        ring
  · refine ⟨⟨s / 16, -(s / 4)⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_three_iff _).2 ⟨?_, ?_⟩⟩, congrArg cliffordPoint ?_⟩
    · change |s / 16| + |-(s / 4)| < 1
      rw [abs_neg, abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change 0 < s / 16
      linarith [hs.1]
    · change -(s / 4) < 0
      linarith [hs.1]
    · rw [fingerFrame_zero]
      unfold fingerArcA
      refine Complex.ext ?_ ?_
      · change -(1 / 2) + s / 16 / 4 = -((1 : ℝ) / 2) + s * 1 / 64
        ring
      · change 1 / 2 - -(s / 4) / 4 = fingerAngle (-((1 : ℝ) / 2)) + s / 16
        rw [fingerAngle_neg_half]
        ring
  · have h1 : 0 ≤ s * t / 64 := div_nonneg (mul_nonneg hs.1.le ht.1) (by norm_num)
    have h2 : s * t ≤ s := by nlinarith [mul_nonneg hs.1.le (sub_nonneg.2 ht.2)]
    refine fingerOff_add_of_mem_Icc (x := -(t / 2)) (ξ := s * t / 64) (η := s / 16)
      (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [hs.1]) (by linarith [hs.2]) ?_ ?_
    · rw [abs_of_nonneg h1]
      linarith [hs.1]
    · rcases le_or_gt t (1 / 2) with h3 | h3
      · linarith
      · have h4 : 0 < s * t := mul_pos hs.1 (by linarith)
        linarith [ht.2]

theorem isFrameArc_fingerArcB : IsFrameArc 0 0 1 2 fingerArcB := by
  have hfa := continuous_fingerAngle
  refine ⟨?_, ?_, ?_, fun t ht => ?_, ⟨1 / 2, by norm_num, fun t ht => ?_⟩,
    ⟨1 / 6, by norm_num, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · exact continuous_complex_mk
      (f := fun x : ℝ × ℝ => (x.1 - 1) / 2 + x.2 * (-(7 / 16) + x.1 * (3 / 8) - (x.1 - 1) / 2))
      (g := fun x : ℝ × ℝ => fingerAngle ((x.1 - 1) / 2) +
        x.2 * (7 / 16 - x.1 * (3 / 8) - fingerAngle ((x.1 - 1) / 2))) (by fun_prop) (by fun_prop)
  · rw [fingerArcB_zero, fingerCenter_zero]
    refine congrArg cliffordPoint (Complex.ext ?_ ?_)
    · change ((0 : ℝ) - 1) / 2 = -(1 / 2)
      norm_num
    · change fingerAngle (((0 : ℝ) - 1) / 2) = 1 / 2
      rw [show ((0 : ℝ) - 1) / 2 = -(1 / 2) by norm_num, fingerAngle_neg_half]
  · rw [fingerArcB_zero, fingerCenter_one]
    refine congrArg cliffordPoint (Complex.ext ?_ ?_)
    · change ((1 : ℝ) - 1) / 2 = 0
      norm_num
    · change fingerAngle (((1 : ℝ) - 1) / 2) = 0
      rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num, fingerAngle_zero]
  · rw [fingerArcB_zero]
    exact ⟨Or.inl (onFinger_self _), fun h => not_onFinger_fingerAngle
      (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩) h.2⟩
  · refine ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, congrArg cliffordPoint ?_⟩
    rw [fingerArcB_zero, (ofReal_mul_I_pow_val (2 * t)).1.1, fingerFrame_zero,
      fingerAngle_of_ge (by linarith [ht.1]) (by linarith [ht.2])]
    refine Complex.ext ?_ ?_
    · change (t - 1) / 2 = -(1 / 2) + 2 * t / 4
      ring
    · change (1 : ℝ) / 2 = 1 / 2 - 0 / 4
      ring
  · refine ⟨6 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, congrArg cliffordPoint ?_⟩
    rw [fingerArcB_zero, (ofReal_mul_I_pow_val (6 * (1 - t))).2.1, fingerFrame_one,
      fingerAngle_of_abs_le_quarter (abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩)]
    refine Complex.ext ?_ ?_
    · change (t - 1) / 2 = (-(6 * (1 - t)) - 2 * 0) / 12
      ring
    · change -(2 * ((t - 1) / 2)) = (0 - 2 * -(6 * (1 - t))) / 12
      ring
  · refine ⟨⟨s / 4, s / 4⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_zero_iff _).2 ⟨?_, ?_⟩⟩, congrArg cliffordPoint ?_⟩
    · change |s / 4| + |s / 4| < 1
      rw [abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change 0 < s / 4
      linarith [hs.1]
    · change 0 < s / 4
      linarith [hs.1]
    · rw [fingerFrame_zero]
      unfold fingerArcB
      rw [show ((0 : ℝ) - 1) / 2 = -(1 / 2) by norm_num, fingerAngle_neg_half]
      refine Complex.ext ?_ ?_
      · change -(1 / 2) + s / 4 / 4 = -(1 / 2) + s * (-(7 / 16) + 0 * (3 / 8) - -(1 / 2))
        ring
      · change 1 / 2 - s / 4 / 4 = 1 / 2 + s * (7 / 16 - 0 * (3 / 8) - 1 / 2)
        ring
  · refine ⟨⟨-(s / 4), s / 4⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_one_iff _).2 ⟨?_, ?_⟩⟩, congrArg cliffordPoint ?_⟩
    · change |-(s / 4)| + |s / 4| < 1
      rw [abs_neg, abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change -(s / 4) < 0
      linarith [hs.1]
    · change 0 < s / 4
      linarith [hs.1]
    · rw [fingerFrame_one]
      unfold fingerArcB
      rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num, fingerAngle_zero]
      refine Complex.ext ?_ ?_
      · change (-(s / 4) - 2 * (s / 4)) / 12 = 0 + s * (-(7 / 16) + 1 * (3 / 8) - 0)
        ring
      · change (s / 4 - 2 * -(s / 4)) / 12 = 0 + s * (7 / 16 - 1 * (3 / 8) - 0)
        ring
  · have h1 := fingerAngle_mem_bigon_closure (x := -((t - 1) / 2)) (by linarith [ht.2])
      (by linarith [ht.1])
    rw [fingerAngle_neg] at h1
    obtain ⟨-, h2⟩ := abs_le.1 (abs_fingerAngle_le ((t - 1) / 2))
    have h3 : FingerBigon (7 / 16 - t * (3 / 8)) (-(7 / 16) + t * (3 / 8)) :=
      ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.2], by linarith [ht.2]⟩
    exact fingerOff_comm.1 (h3.add_mul_sub h2 (by linarith [ht.1]) (by linarith [h1.2.2])
      (by linarith [h1.2.1]) hs.1 hs.2).fingerOff

theorem isFrameArc_fingerArcC : IsFrameArc 2 0 0 2 fingerArcC := by
  have hfa := continuous_fingerAngle
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_four
  refine ⟨?_, ?_, ?_, fun t ht => ?_, ⟨1 / 28, by norm_num, fun t ht => ?_⟩,
    ⟨1 / 28, by norm_num, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · exact continuous_complex_mk
      (f := fun x : ℝ × ℝ => 1 / 2 + x.1 * (2 * Real.pi - 1) + x.2 * (1 - 2 * x.1) / 64)
      (g := fun x : ℝ × ℝ => fingerAngle (1 / 2 + x.1 * (2 * Real.pi - 1)) + -(x.2 / 16))
      (by fun_prop) (by fun_prop)
  · rw [fingerArcC_zero, fingerCenter_two, zero_mul, add_zero, fingerAngle_half]
  · rw [fingerArcC_zero, fingerCenter_zero, one_mul,
      show (1 : ℝ) / 2 + (2 * Real.pi - 1) = -(1 / 2) + 2 * Real.pi by ring,
      fingerAngle_add_two_pi, fingerAngle_neg_half]
    exact cliffordPoint_eq_of ⟨1, by simp⟩ ⟨0, by simp⟩
  · have h1 : 0 < t * (2 * Real.pi - 1) := mul_pos ht.1 (by linarith)
    have h2 : 0 < (1 - t) * (2 * Real.pi - 1) := mul_pos (by linarith [ht.2]) (by linarith)
    rw [fingerArcC_zero]
    exact ⟨Or.inl (onFinger_self _), fun h => not_onFinger_fingerAngle
      (Or.inr (Or.inr ⟨by linarith, by linarith⟩)) h.2⟩
  · have h1 : 0 < t * (2 * Real.pi - 1) := mul_pos ht.1 (by linarith)
    have h2 : t * (2 * Real.pi - 1) < 1 / 4 := by nlinarith [ht.1, ht.2]
    refine ⟨4 * (t * (2 * Real.pi - 1)), ⟨by linarith, by linarith⟩, congrArg cliffordPoint ?_⟩
    rw [fingerArcC_zero, (ofReal_mul_I_pow_val _).1.1, fingerFrame_two,
      fingerAngle_of_le (by linarith) (by linarith)]
    refine Complex.ext ?_ ?_
    · change 1 / 2 + t * (2 * Real.pi - 1) = 1 / 2 + 4 * (t * (2 * Real.pi - 1)) / 4
      ring
    · change -((1 : ℝ) / 2) = -(1 / 2) - 0 / 4
      ring
  · have h1 : 0 < (1 - t) * (2 * Real.pi - 1) := mul_pos (by linarith [ht.2]) (by linarith)
    have h2 : (1 - t) * (2 * Real.pi - 1) < 1 / 4 := by nlinarith [ht.1, ht.2]
    refine ⟨4 * ((1 - t) * (2 * Real.pi - 1)), ⟨by linarith, by linarith⟩, ?_⟩
    rw [fingerArcC_zero, (ofReal_mul_I_pow_val _).2.1, fingerFrame_zero,
      show 1 / 2 + t * (2 * Real.pi - 1) =
        -(1 / 2) - (1 - t) * (2 * Real.pi - 1) + 2 * Real.pi by ring,
      fingerAngle_add_two_pi, fingerAngle_of_ge (by linarith) (by linarith)]
    refine cliffordPoint_eq_of ⟨1, ?_⟩ ⟨0, ?_⟩
    · change -(1 / 2) - (1 - t) * (2 * Real.pi - 1) + 2 * Real.pi =
        -(1 / 2) + -(4 * ((1 - t) * (2 * Real.pi - 1))) / 4 + ((1 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast
      ring
    · change (1 : ℝ) / 2 = 1 / 2 - 0 / 4 + ((0 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast
      ring
  · refine ⟨⟨s / 16, s / 4⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_zero_iff _).2 ⟨?_, ?_⟩⟩, congrArg cliffordPoint ?_⟩
    · change |s / 16| + |s / 4| < 1
      rw [abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change 0 < s / 16
      linarith [hs.1]
    · change 0 < s / 4
      linarith [hs.1]
    · rw [fingerFrame_two]
      unfold fingerArcC
      rw [zero_mul, add_zero, fingerAngle_half]
      refine Complex.ext ?_ ?_
      · change 1 / 2 + s / 16 / 4 = 1 / 2 + s * (1 - 2 * 0) / 64
        ring
      · change -(1 / 2) - s / 4 / 4 = -(1 / 2) + -(s / 16)
        ring
  · refine ⟨⟨-(s / 16), s / 4⟩, ⟨norm_lt_one_of_abs_add_abs_lt ?_,
      (quarter_one_iff _).2 ⟨?_, ?_⟩⟩, ?_⟩
    · change |-(s / 16)| + |s / 4| < 1
      rw [abs_neg, abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    · change -(s / 16) < 0
      linarith [hs.1]
    · change 0 < s / 4
      linarith [hs.1]
    · rw [fingerFrame_zero]
      unfold fingerArcC
      rw [one_mul, show (1 : ℝ) / 2 + (2 * Real.pi - 1) = -(1 / 2) + 2 * Real.pi by ring,
        fingerAngle_add_two_pi, fingerAngle_neg_half]
      refine cliffordPoint_eq_of ⟨-1, ?_⟩ ⟨0, ?_⟩
      · change -(1 / 2) + -(s / 16) / 4 =
          -(1 / 2) + 2 * Real.pi + s * (1 - 2 * 1) / 64 + ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      · change 1 / 2 - s / 4 / 4 = 1 / 2 + -(s / 16) + ((0 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
  · have h1 : 0 ≤ s * t := mul_nonneg hs.1.le ht.1
    have h2 : 0 ≤ s * (1 - t) := mul_nonneg hs.1.le (sub_nonneg.2 ht.2)
    have h3 : 0 ≤ t * (2 * Real.pi - 1 - s / 32) := mul_nonneg ht.1 (by linarith [hs.2])
    have h4 : 0 ≤ (1 - t) * (2 * Real.pi - 1 - s / 32) :=
      mul_nonneg (sub_nonneg.2 ht.2) (by linarith [hs.2])
    have h5 : |s * (1 - 2 * t) / 64| ≤ s / 64 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : |-(s / 16)| = s / 16 := by rw [abs_neg, abs_of_pos (by linarith [hs.1])]
    refine fingerOff_add_of_mem_Ioo (x := 1 / 2 + t * (2 * Real.pi - 1))
      (ξ := s * (1 - 2 * t) / 64) (η := -(s / 16)) ?_ ?_ ?_ ?_
    · linarith [hs.1]
    · linarith [hs.1]
    · rw [h6]
      linarith [hs.1]
    · rw [h6]
      linarith [hs.2]

/-- Every end of the finger code is the start of an arc of the finger diagram to the end that
the code pairs with it. -/
theorem exists_isFrameArc (d : Fin 3 × ZMod 4) :
    ∃ g : ℝ → ℝ → ℂ, IsFrameArc d.1 d.2 (fingerEdge d).1 (fingerEdge d).2 g := by
  have hA := isFrameArc_fingerArcA
  have hB := isFrameArc_fingerArcB
  have hC := isFrameArc_fingerArcC
  have hd : d = (1, 2) ∨ d = (0, 0) ∨ d = (2, 0) ∨ d = (1, 0) ∨ d = (2, 2) ∨ d = (0, 2) ∨
      d = (2, 3) ∨ d = (1, 3) ∨ d = (2, 1) ∨ d = (0, 1) ∨ d = (1, 1) ∨ d = (0, 3) := by
    revert d
    decide
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hA⟩
  · exact ⟨_, hB⟩
  · exact ⟨_, hC⟩
  · exact ⟨_, hA.neg⟩
  · exact ⟨_, hB.neg⟩
  · exact ⟨_, hC.neg⟩
  · exact ⟨_, hA.swap⟩
  · exact ⟨_, hB.swap⟩
  · exact ⟨_, hC.swap⟩
  · exact ⟨_, hA.neg.swap⟩
  · exact ⟨_, hB.neg.swap⟩
  · exact ⟨_, hC.neg.swap⟩

end HeegaardFloer
