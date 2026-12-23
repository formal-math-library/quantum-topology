/-
Discs bounded by a circle of the standard Hopf link meet the other circle.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Topology.PuncturedPlaneLoop

/-!
# The circles of the Hopf link are linked

The standard Hopf link in Euclidean `3`-space consists of the circles `Knot.xyCircle 0`,
`t ↦ (cos t, sin t, 0)`, and `Knot.xzCircle 1`, `t ↦ (1 + cos t, 0, sin t)`.  This file shows that
every continuous disc bounded by one of them meets the other one.  The proof evaluates on the disc
a complex function that vanishes exactly on the other circle and whose values on the boundary of
the disc wind once around the origin.

## Main results

* `Complex.not_exists_offset_circle_contraction`: the circle `t ↦ c + r * exp (2 π i t)` with
  `‖c‖ < ‖r‖` is not null-homotopic in the punctured plane.
* `Complex.exists_eq_zero_of_boundary_offset_circle`: a continuous function on the closed unit
  disc with boundary values `t ↦ c + r * exp (± i t)`, `‖c‖ < ‖r‖`, has a zero.
* `Kirby.exists_eq_xzCircle_of_boundary_xyCircle`: a disc bounded by `Knot.xyCircle 0` meets
  `Knot.xzCircle 1`.
* `Kirby.exists_eq_xyCircle_of_boundary_xzCircle`: a disc bounded by `Knot.xzCircle 1` meets
  `Knot.xyCircle 0`.
-/

open scoped Real
open Set

/-! ### Circles around the origin with shifted centre

`Complex.not_exists_circle_contraction` says that the circle `t ↦ r * exp (2 π i t)` cannot be
contracted in the punctured plane.  The same holds for circles whose centre `c` is not the origin
but which still surround the origin (`‖c‖ < ‖r‖`); hence a continuous complex function on the
closed unit disc whose boundary values run once along such a circle vanishes somewhere in the
disc. -/

namespace Complex

/-- There is no family of loops of period one in the punctured plane, continuous on the strip
`[0, 1] × ℝ`, which starts at the circle `t ↦ c + r * exp (2 π i t)` around the origin
(`‖c‖ < ‖r‖`) and ends at a constant loop. -/
theorem not_exists_offset_circle_contraction {c r : ℂ} (hcr : ‖c‖ < ‖r‖) (H : ℝ × ℝ → ℂ)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ univ))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t) ≠ 0)
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t + 1) = H (s, t))
    (hstart : ∀ t : ℝ, H (0, t) = c + r * Complex.exp (2 * π * Complex.I * t))
    (hend : ∀ t : ℝ, H (1, t) = H (1, 0)) : False := by
  -- extend `H` to all of `ℝ × ℝ` by clamping the first variable
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let cl : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) 1 h01 s : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclmem : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s => (Set.projIcc (0 : ℝ) 1 h01 s).2
  have hcl_of_mem : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl]
    rw [Set.projIcc_of_mem h01 hs]
  let Hc : ℝ × ℝ → ℂ := fun p => H (cl p.1, p.2)
  have hHc : Continuous Hc :=
    hH.comp_continuous (by fun_prop) fun p => ⟨hclmem p.1, mem_univ _⟩
  -- first shrink the offset, then follow `H`
  let G : ℝ × ℝ → ℂ := fun p =>
    if p.1 ≤ 1 / 2 then (2 * p.1 : ℝ) * c + r * Complex.exp (2 * π * Complex.I * p.2)
    else Hc (2 * p.1 - 1, p.2)
  have hG : Continuous G := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const ?_
    intro p hp
    have h0 : cl (2 * p.1 - 1) = 0 := by
      rw [hp]; norm_num; exact hcl_of_mem 0 ⟨le_rfl, h01⟩
    have h1 : Hc (2 * p.1 - 1, p.2) = c + r * Complex.exp (2 * π * Complex.I * p.2) := by
      simp only [Hc, h0, hstart]
    rw [h1, hp]
    norm_num
  refine not_exists_circle_contraction_of_continuousOn r G hG.continuousOn ?_ ?_ ?_ ?_
  · intro s hs t
    by_cases h : s ≤ 1 / 2
    · simp only [G, h, if_true]
      intro h0
      have h1 : r * Complex.exp (2 * π * Complex.I * t) = -((2 * s : ℝ) * c) := by
        linear_combination h0
      have h2 : ‖r‖ = ‖((2 * s : ℝ) : ℂ)‖ * ‖c‖ := by
        have := congrArg norm h1
        rw [norm_mul, norm_neg, norm_mul] at this
        rw [← this]
        have : ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := by
          rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [this, mul_one]
      have h3 : ‖((2 * s : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hs.1]
      have h4 : ‖((2 * s : ℝ) : ℂ)‖ * ‖c‖ ≤ ‖c‖ := by
        calc ‖((2 * s : ℝ) : ℂ)‖ * ‖c‖ ≤ 1 * ‖c‖ :=
              mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = ‖c‖ := one_mul _
      linarith
    · simp only [G, h, if_false, Hc]
      exact hne _ (hclmem _) _
  · intro s hs t
    by_cases h : s ≤ 1 / 2
    · simp only [G, h, if_true]
      congr 2
      push_cast
      rw [mul_add, Complex.exp_add]
      simp
    · simp only [G, h, if_false, Hc]
      exact hper _ (hclmem _) _
  · intro t
    simp [G]
  · intro t
    have h : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have h1 : cl (2 * 1 - 1) = 1 := by
      norm_num; exact hcl_of_mem 1 ⟨h01, le_rfl⟩
    simp only [G, h, if_false, Hc, h1]
    exact hend t

/-- A continuous complex function on the closed unit disc whose values on the boundary circle run
once around the origin, as `t ↦ c + r * exp (± i t)` with `‖c‖ < ‖r‖`, has a zero in the disc. -/
theorem exists_eq_zero_of_boundary_offset_circle {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) {c r : ℂ} (hcr : ‖c‖ < ‖r‖) {σ : ℝ}
    (hσ : σ * σ = 1)
    (hb : ∀ t : ℝ, f (Complex.exp (t * Complex.I)) = c + r * Complex.exp (σ * t * Complex.I)) :
    ∃ w ∈ Metric.closedBall (0 : ℂ) 1, f w = 0 := by
  by_contra hcon
  push Not at hcon
  have hnorm : ∀ x : ℝ, ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  let φ : ℝ × ℝ → ℂ := fun p =>
    ((1 - p.1 : ℝ) : ℂ) * Complex.exp ((σ * (2 * π * p.2) : ℝ) * Complex.I)
  have hφ : Continuous φ := by fun_prop
  have hφmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), φ p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rintro ⟨s, t⟩ ⟨hs, -⟩
    simp only [φ, mem_closedBall_zero_iff, norm_mul, hnorm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hσ' : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  refine not_exists_offset_circle_contraction hcr (fun p => f (φ p))
    (hf.comp hφ.continuousOn hφmem) ?_ ?_ ?_ ?_
  · intro s hs t
    exact hcon _ (hφmem (s, t) ⟨hs, mem_univ _⟩)
  · intro s hs t
    have : φ (s, t + 1) = φ (s, t) := by
      simp only [φ]
      congr 1
      rcases hσ' with h | h
      · rw [h]
        push_cast
        rw [show (1 * (2 * (π : ℂ) * ((t : ℂ) + 1)) * Complex.I) =
          1 * (2 * π * t) * Complex.I + 2 * π * Complex.I by ring, Complex.exp_add,
          Complex.exp_two_pi_mul_I, mul_one]
      · rw [h]
        push_cast
        rw [show (-1 * (2 * (π : ℂ) * ((t : ℂ) + 1)) * Complex.I) =
          -1 * (2 * π * t) * Complex.I - 2 * π * Complex.I by ring, Complex.exp_sub,
          Complex.exp_two_pi_mul_I, div_one]
    simp only [this]
  · intro t
    have h1 : φ (0, t) = Complex.exp ((σ * (2 * π * t) : ℝ) * Complex.I) := by
      simp [φ]
    have h2 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
    have h3 : (σ : ℂ) * ((σ * (2 * π * t) : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I * t := by
      push_cast
      linear_combination (2 * (π : ℂ) * t * Complex.I) * h2
    simp only [h1, hb, h3]
  · intro t
    simp [φ]

end Complex

/-! ### Discs bounded by the circles of the Hopf link -/

namespace Kirby

/-- Two real numbers whose squares add up to `1` are the cosine and the sine of an angle. -/
theorem exists_cos_sin_of_sq_add_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ s : ℝ, a = Real.cos s ∧ b = Real.sin s := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [h]
  have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hz, div_one]
  · rw [Complex.sin_arg, hz, div_one]

/-- The real part of `a + b i` for real `a`, `b`. -/
theorem re_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

/-- The imaginary part of `a + b i` for real `a`, `b`. -/
theorem im_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- The circle `t ↦ a + b * exp (± i t)` written through cosine and sine. -/
theorem ofReal_add_mul_exp (a b σ t : ℝ) :
    (a : ℂ) + (b : ℂ) * Complex.exp ((σ : ℂ) * t * Complex.I) =
      ((a + b * Real.cos (σ * t) : ℝ) : ℂ) + ((b * Real.sin (σ * t) : ℝ) : ℂ) * Complex.I := by
  have e : ((σ : ℂ) * t * Complex.I) = ((σ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e]
  apply Complex.ext
  · rw [re_ofReal_add_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  · rw [im_ofReal_add_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_add]

/-- A continuous disc in `ℝ³` bounded by the round circle `t ↦ (cos t, sin t, 0)` meets the round
circle `s ↦ (1 + cos s, 0, sin s)`: the two circles of the standard Hopf link are linked. -/
theorem exists_eq_xzCircle_of_boundary_xyCircle {d : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hd : ContinuousOn d (Metric.closedBall 0 1))
    (hb : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = Knot.xyCircle 0 t) :
    ∃ w ∈ Metric.closedBall (0 : ℂ) 1, ∃ s : ℝ, d w = Knot.xzCircle 1 s := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
    (((p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * p 1 : ℝ) : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hf : ContinuousOn (fun w => g (d w)) (Metric.closedBall 0 1) := hg.comp_continuousOn hd
  have hcr : ‖((1 : ℝ) : ℂ)‖ < ‖((-2 : ℝ) : ℂ)‖ := by norm_num
  have hb' : ∀ t : ℝ, g (d (Complex.exp (t * Complex.I))) =
      ((1 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) * t * Complex.I) := by
    intro t
    rw [hb, ofReal_add_mul_exp]
    have h1 : (Knot.xyCircle 0 t) 0 = Real.cos t := by simp [Knot.xyCircle]
    have h2 : (Knot.xyCircle 0 t) 1 = Real.sin t := by simp [Knot.xyCircle]
    have h3 : (Knot.xyCircle 0 t) 2 = 0 := by simp [Knot.xyCircle]
    simp only [g, h1, h2, h3]
    have h4 : Real.cos (-1 * t) = Real.cos t := by rw [neg_one_mul, Real.cos_neg]
    have h5 : Real.sin (-1 * t) = -Real.sin t := by rw [neg_one_mul, Real.sin_neg]
    rw [h4, h5]
    congr 2
    · nlinarith [Real.sin_sq_add_cos_sq t]
    · congr 1
      ring
  obtain ⟨w, hw, hw0⟩ := Complex.exists_eq_zero_of_boundary_offset_circle hf hcr
    (by norm_num : (-1 : ℝ) * (-1) = 1) hb'
  have hre := congrArg Complex.re hw0
  have him := congrArg Complex.im hw0
  simp only [g] at hre him
  rw [re_ofReal_add_ofReal_mul_I, Complex.zero_re] at hre
  rw [im_ofReal_add_ofReal_mul_I, Complex.zero_im] at him
  have h1 : d w 1 = 0 := by linarith
  have h2 : (d w 0 - 1) ^ 2 + d w 2 ^ 2 = 1 := by rw [h1] at hre; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_cos_sin_of_sq_add_sq h2
  refine ⟨w, hw, s, ?_⟩
  ext i
  fin_cases i
  · simp [Knot.xzCircle]; linarith
  · simp [Knot.xzCircle, h1]
  · simp [Knot.xzCircle, hs2]

/-- A continuous disc in `ℝ³` bounded by the round circle `t ↦ (1 + cos t, 0, sin t)` meets the
round circle `s ↦ (cos s, sin s, 0)`. -/
theorem exists_eq_xyCircle_of_boundary_xzCircle {d : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hd : ContinuousOn d (Metric.closedBall 0 1))
    (hb : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = Knot.xzCircle 1 t) :
    ∃ w ∈ Metric.closedBall (0 : ℂ) 1, ∃ s : ℝ, d w = Knot.xyCircle 0 s := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
    ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * p 2 : ℝ) : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hf : ContinuousOn (fun w => g (d w)) (Metric.closedBall 0 1) := hg.comp_continuousOn hd
  have hcr : ‖((1 : ℝ) : ℂ)‖ < ‖((2 : ℝ) : ℂ)‖ := by norm_num
  have hb' : ∀ t : ℝ, g (d (Complex.exp (t * Complex.I))) =
      ((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * t * Complex.I) := by
    intro t
    rw [hb, ofReal_add_mul_exp]
    have h1 : (Knot.xzCircle 1 t) 0 = 1 + Real.cos t := by simp [Knot.xzCircle]
    have h2 : (Knot.xzCircle 1 t) 1 = 0 := by simp [Knot.xzCircle]
    have h3 : (Knot.xzCircle 1 t) 2 = Real.sin t := by simp [Knot.xzCircle]
    simp only [g, h1, h2, h3, one_mul]
    congr 2
    nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨w, hw, hw0⟩ := Complex.exists_eq_zero_of_boundary_offset_circle hf hcr
    (by norm_num : (1 : ℝ) * 1 = 1) hb'
  have hre := congrArg Complex.re hw0
  have him := congrArg Complex.im hw0
  simp only [g] at hre him
  rw [re_ofReal_add_ofReal_mul_I, Complex.zero_re] at hre
  rw [im_ofReal_add_ofReal_mul_I, Complex.zero_im] at him
  have h1 : d w 2 = 0 := by linarith
  have h2 : d w 0 ^ 2 + d w 1 ^ 2 = 1 := by rw [h1] at hre; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_cos_sin_of_sq_add_sq h2
  refine ⟨w, hw, s, ?_⟩
  ext i
  fin_cases i
  · simp [Knot.xyCircle, hs1]
  · simp [Knot.xyCircle, hs2]
  · simp [Knot.xyCircle, h1]

end Kirby
