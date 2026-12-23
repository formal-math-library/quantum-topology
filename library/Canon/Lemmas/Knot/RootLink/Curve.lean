/-
The curve over the strip at a point where it meets the sphere.
-/
import Canon.Lemmas.Knot.RootLink.Strands

/-!
# The curve at the sphere

Over a point of the strip the zero set of the polynomial is smooth, with a tangent vector that
points out of the ball.

## Main results

* `Knot.RootLink.Strip.tangent_spec`: the tangent vector `tangent` across the strip.
* `Knot.RootLink.Strip.eq_smul_tangent`: the tangent line is spanned by it.
* `Knot.RootLink.exists_pos_smul`: the orientation of a velocity along the sphere.
-/

open scoped ContDiff InnerProductSpace ComplexConjugate
open Set MvPolynomial Knot.TransverseCLink

noncomputable section

namespace Knot.RootLink

/-- The differential respects differences of a vector and a multiple of another. -/
theorem differential_sub_smul (f : MvPolynomial (Fin 2) ℂ) (p v w : Fin 2 → ℂ) (k : ℂ) :
    differential f p (v - k • w) = differential f p v - k * differential f p w := by
  simp [differential, Fin.sum_univ_two]
  ring

/-- The radial value of a complex multiple. -/
theorem radial_smul (p v : Fin 2 → ℂ) (k : ℂ) :
    radial p (k • v) = (k * ∑ j, conj (p j) * v j).re := by
  simp only [radial, Finset.mul_sum, Complex.re_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]

/-- On a complex line spanned by an outward vector `u`, a velocity `μ • u` along the sphere with
`0 < μ.im` is `(a + b i) • v` with `0 < b` for every outward vector `v` of the line. -/
theorem exists_pos_smul {p u v : Fin 2 → ℂ} {k μ : ℂ} (hu : 0 < radial p u) (hv : v = k • u)
    (hout : 0 < radial p v) (hτ : radial p (μ • u) = 0) (hμ : 0 < μ.im) :
    ∃ a b : ℝ, 0 < b ∧ μ • u = ((a : ℂ) + b * Complex.I) • v := by
  set q := ∑ j, conj (p j) * u j with hq
  have hq1 : 0 < q.re := by
    rw [hq, Complex.re_sum]
    exact hu
  rw [hv, radial_smul] at hout
  rw [radial_smul] at hτ
  simp only [Complex.mul_re] at hout hτ
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hout
  refine ⟨(μ / k).re, (μ / k).im, ?_, ?_⟩
  · have hid : (μ.im * k.re - μ.re * k.im) * q.re = μ.im * (k.re * q.re - k.im * q.im) := by
      linear_combination (-k.im) * hτ
    have h1 : 0 < (μ.im * k.re - μ.re * k.im) := by
      refine (pos_iff_pos_of_mul_pos ?_).2 hq1
      rw [hid]
      exact mul_pos hμ hout
    rw [Complex.div_im, ← sub_div]
    exact div_pos h1 (Complex.normSq_pos.2 hk)
  · rw [Complex.re_add_im, hv, smul_smul, div_mul_cancel₀ μ hk]

namespace Strip

variable {n : ℕ} {A : Fin n → Polynomial ℂ} {π : Equiv.Perm (Fin n)} (D : Strip A π)

/-- The point of `ℂ²` over the point `(s, θ)` of the sheet `b`. -/
def curvePoint (ε : ℝ) (b : Fin n) (s θ : ℝ) : Fin 2 → ℂ :=
  ![stripPoint D.η (s, θ), ε * D.root b (s, θ)]

/-- The velocity of the curve across the strip. -/
def tangent (ε : ℝ) (b : Fin n) (s θ : ℝ) : Fin 2 → ℂ :=
  ![((D.η * Real.cos s : ℝ) : ℂ) * stripPoint D.η (s, θ), ε * D.root' b (s, θ)]

/-- The points over the strip are zeros of the polynomial. -/
theorem eval_curvePoint (ε : ℝ) (b : Fin n) (s θ : ℝ) :
    eval (D.curvePoint ε b s θ) (poly (ε : ℂ) A) = 0 := by
  rw [curvePoint, eval_poly, (D.isRoots (s, θ)).eval_apply b, mul_zero]

/-- Over the strip the derivative in the second variable does not vanish. -/
theorem pderiv_one_ne_zero {ε : ℝ} (hε : ε ≠ 0) (b : Fin n) (s θ : ℝ) :
    eval (D.curvePoint ε b s θ) (pderiv 1 (poly (ε : ℂ) A)) ≠ 0 := by
  intro h
  have h1 := mul_eval_pderiv_poly (ε : ℂ) A (stripPoint D.η (s, θ)) (D.root b (s, θ))
  rw [curvePoint] at h
  rw [h, mul_zero, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 hε) h1
  · exact (D.isRoots _).evalDeriv_ne_zero (D.injective_root _) b h1

/-- The tangent vector is the derivative across the strip. -/
theorem hasDerivAt_curvePoint (ε : ℝ) (b : Fin n) (s θ : ℝ) :
    HasDerivAt (fun x => D.curvePoint ε b x θ) (D.tangent ε b s θ) s := by
  refine hasDerivAt_pi.2 fun j => ?_
  fin_cases j
  · have h := ((((Real.hasDerivAt_sin s).const_mul D.η).ofReal_comp).add_const
      ((θ : ℂ) * Complex.I)).cexp
    simpa [curvePoint, tangent, stripPoint, mul_comm] using! h
  · exact (D.hasDerivAt_root b s θ).const_mul (ε : ℂ)

/-- The squared norm of a point over the strip is `height + 1`. -/
theorem norm_sq_curvePoint (ε : ℝ) (b : Fin n) (s θ : ℝ) :
    ‖D.curvePoint ε b s θ 0‖ ^ 2 + ‖D.curvePoint ε b s θ 1‖ ^ 2 = D.height ε b θ s + 1 := by
  simp only [curvePoint, Matrix.cons_val_zero, Matrix.cons_val_one, norm_stripPoint, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, height]
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (D.η * Real.sin s) = 2 * D.η * Real.sin s by
    push_cast; ring]
  ring

/-- The radial value along a curve in `ℂ²` is half the derivative of the squared norm. -/
theorem hasDerivAt_norm_sq {γ : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun x => ‖γ x 0‖ ^ 2 + ‖γ x 1‖ ^ 2) (2 * radial (γ t) v) t := by
  refine ((hasDerivAt_pi.1 h 0).norm_sq.add (hasDerivAt_pi.1 h 1).norm_sq).congr_deriv ?_
  simp only [radial, Fin.sum_univ_two, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The tangent vector lies in the kernel of the differential and points out of the ball. -/
theorem tangent_spec {ε : ℝ} (hε : D.IsSmall ε) (b : Fin n) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (θ : ℝ) :
    differential (poly (ε : ℂ) A) (D.curvePoint ε b s θ) (D.tangent ε b s θ) = 0 ∧
      0 < radial (D.curvePoint ε b s θ) (D.tangent ε b s θ) := by
  have hγ := D.hasDerivAt_curvePoint ε b s θ
  constructor
  · have h := hasDerivAt_eval (poly (ε : ℂ) A) hγ
    simp only [eval_curvePoint] at h
    exact h.unique (hasDerivAt_const s 0)
  · have h := hasDerivAt_norm_sq hγ
    simp only [norm_sq_curvePoint] at h
    have h1 := h.unique ((D.hasDerivAt_height ε b θ s).add_const 1)
    linarith [half_pos D.slope_pos, D.half_slope_le_height' hε b θ hs]

/-- A vector in the kernel of the differential is the multiple of the tangent vector with the
same first coordinate. -/
theorem eq_smul_tangent {ε : ℝ} (hε : D.IsSmall ε) (b : Fin n) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (θ : ℝ) {v : Fin 2 → ℂ} {k : ℂ}
    (hv : differential (poly (ε : ℂ) A) (D.curvePoint ε b s θ) v = 0)
    (hk : v 0 = k * D.tangent ε b s θ 0) : v = k • D.tangent ε b s θ := by
  have h := differential_sub_smul (poly (ε : ℂ) A) (D.curvePoint ε b s θ) v (D.tangent ε b s θ) k
  rw [hv, (D.tangent_spec hε b hs θ).1, mul_zero, sub_zero] at h
  simp only [differential, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk,
    sub_self, mul_zero, zero_add, mul_eq_zero] at h
  funext j
  fin_cases j
  · exact hk
  · exact sub_eq_zero.1 (h.resolve_left (D.pderiv_one_ne_zero hε.pos.ne' b s θ))

/-- The first coordinate of the tangent vector does not vanish. -/
theorem tangent_zero_ne_zero {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ε : ℝ) (b : Fin n) (θ : ℝ) :
    D.tangent ε b s θ 0 ≠ 0 := by
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [tangent, Matrix.cons_val_zero, stripPoint, ne_eq, mul_eq_zero, Complex.exp_ne_zero,
    or_false, Complex.ofReal_eq_zero]
  exact not_or.2 ⟨D.η_pos.ne', hcos.ne'⟩

end Strip

end Knot.RootLink
