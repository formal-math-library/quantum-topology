/-
Lemmas only: in a disc of a tube the height and the sign of the cut turn positively at the suture.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cut in a disc of a tube

In a disc of a tube the height of the exterior is the squared radius less one, its sign is `2` and
the sheet is the angle.  Where the height and the sign of the thin cut vanish together, their
differentials turn the same way as the disc.

## Main results

* `FloerLinks.Detection.discTwist_pos`
-/

open Filter Topology

namespace FloerLinks.Detection

/-- The derivative at a point of a function along a line of the plane. -/
theorem fderiv_eq_of_hasDerivAt_line {F : ℂ → ℝ} {w v : ℂ} {d : ℝ} (hF : DifferentiableAt ℝ F w)
    (h : HasDerivAt (fun u : ℝ => F (w + u • v)) d 0) : fderiv ℝ F w v = d :=
  hF.hasFDerivAt.hasLineDerivAt v |>.unique h

/-- **At the suture the cut turns with the disc.** -/
theorem discTwist_pos {w₀ : ℂ} {ε : ℝ} {F S : ℂ → ℝ} (hw : 1 < ‖w₀‖) (hε : 0 < ε)
    (hF : F =ᶠ[𝓝 w₀] fun w => (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) - ε)
    (hS : S =ᶠ[𝓝 w₀] fun w => (2 - 2 * (w.re / ‖w‖)) * 2 - (‖w‖ ^ 2 - 1) * (w.im / ‖w‖))
    (hF0 : F w₀ = 0) (hS0 : S w₀ = 0) :
    0 < fderiv ℝ F w₀ 1 * fderiv ℝ S w₀ Complex.I -
      fderiv ℝ F w₀ Complex.I * fderiv ℝ S w₀ 1 := by
  rw [hF.fderiv_eq, hS.fderiv_eq]
  rw [hF.eq_of_nhds] at hF0
  rw [hS.eq_of_nhds] at hS0
  set x := w₀.re with hx
  set y := w₀.im with hy
  set r := ‖w₀‖ with hr
  have hr0 : 0 < r := zero_lt_one.trans hw
  have hne : w₀ ≠ 0 := norm_pos_iff.1 hr0
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; ring
  set c := x / r with hc
  set s := y / r with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs]; field_simp; linarith [hxy]
  set G := 2 - 2 * c with hG
  set h := r ^ 2 - 1 with hh
  -- the functions along the two coordinate lines
  have hnorm : ∀ a b : ℝ, ∀ u : ℝ, ‖w₀ + u • (⟨a, b⟩ : ℂ)‖ =
      √((x + u * a) ^ 2 + (y + u * b) ^ 2) := fun a b u => by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hx, hy]
    congr 1; ring
  have hd : ∀ a b : ℝ, HasDerivAt (fun u : ℝ => ‖w₀ + u • (⟨a, b⟩ : ℂ)‖)
      (a * c + b * s) 0 := fun a b => by
    simp only [hnorm]
    have h1 : HasDerivAt (fun u : ℝ => (x + u * a) ^ 2) (2 * x * a) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x).fun_pow 2
    have h2 : HasDerivAt (fun u : ℝ => (y + u * b) ^ 2) (2 * y * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y).fun_pow 2
    have h3 := (h1.fun_add h2).sqrt (by simp [hxy, hr0.ne'])
    refine h3.congr_deriv ?_
    simp only [zero_mul, add_zero, hxy, Real.sqrt_sq hr0.le, hc, hs]
    field_simp
  have hre : ∀ a b : ℝ, HasDerivAt (fun u : ℝ => (w₀ + u • (⟨a, b⟩ : ℂ)).re) a 0 := fun a b => by
    simpa [Complex.real_smul] using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
  have him : ∀ a b : ℝ, HasDerivAt (fun u : ℝ => (w₀ + u • (⟨a, b⟩ : ℂ)).im) b 0 := fun a b => by
    simpa [Complex.real_smul] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
  have h0 : ∀ a b : ℝ, w₀ + (0 : ℝ) • (⟨a, b⟩ : ℂ) = w₀ := fun a b => by simp
  have hN : ∀ a b : ℝ, ‖w₀ + (0 : ℝ) • (⟨a, b⟩ : ℂ)‖ ≠ 0 := fun a b => by
    rw [h0]; exact hr0.ne'
  have hFl : ∀ a b : ℝ, HasDerivAt
      (fun u : ℝ => (fun w : ℂ => (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) - ε)
        (w₀ + u • (⟨a, b⟩ : ℂ)))
      (-(2 * ((a * r - x * (a * c + b * s)) / r ^ 2)) * h + G * (2 * r * (a * c + b * s))) 0 :=
    fun a b => by
      have h1 := ((((hre a b).fun_div (hd a b) (hN a b)).const_mul (2 : ℝ)).const_sub
        (2 : ℝ)).fun_mul (((hd a b).fun_pow 2).sub_const 1) |>.sub_const ε
      refine h1.congr_deriv ?_
      simp only [h0, ← hr, ← hx, hG, hh, hc]
      ring
  have hSl : ∀ a b : ℝ, HasDerivAt
      (fun u : ℝ => (fun w : ℂ => (2 - 2 * (w.re / ‖w‖)) * 2 - (‖w‖ ^ 2 - 1) * (w.im / ‖w‖))
        (w₀ + u • (⟨a, b⟩ : ℂ)))
      (-(2 * ((a * r - x * (a * c + b * s)) / r ^ 2)) * 2 -
        (2 * r * (a * c + b * s) * s + h * ((b * r - y * (a * c + b * s)) / r ^ 2))) 0 :=
    fun a b => by
      have h1 := (((((hre a b).fun_div (hd a b) (hN a b)).const_mul (2 : ℝ)).const_sub
        (2 : ℝ)).mul_const (2 : ℝ)).fun_sub ((((hd a b).fun_pow 2).sub_const 1).fun_mul
          ((him a b).fun_div (hd a b) (hN a b)))
      refine h1.congr_deriv ?_
      simp only [h0, ← hr, ← hx, ← hy, hh, hs]
      ring
  have hdn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) w₀ := differentiableAt_id.norm ℝ hne
  have hdre : DifferentiableAt ℝ (fun w : ℂ => w.re / ‖w‖) w₀ := by
    simp only [div_eq_mul_inv]
    exact Complex.reCLM.differentiableAt.fun_mul (hdn.fun_inv (by rw [← hr]; exact hr0.ne'))
  have hdim : DifferentiableAt ℝ (fun w : ℂ => w.im / ‖w‖) w₀ := by
    simp only [div_eq_mul_inv]
    exact Complex.imCLM.differentiableAt.fun_mul (hdn.fun_inv (by rw [← hr]; exact hr0.ne'))
  have hFd : DifferentiableAt ℝ
      (fun w : ℂ => (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) - ε) w₀ :=
    (((hdre.const_mul 2).const_sub 2).mul ((hdn.fun_pow 2).sub_const 1)).sub_const ε
  have hSd : DifferentiableAt ℝ
      (fun w : ℂ => (2 - 2 * (w.re / ‖w‖)) * 2 - (‖w‖ ^ 2 - 1) * (w.im / ‖w‖)) w₀ :=
    (((hdre.const_mul 2).const_sub 2).mul_const 2).sub (((hdn.fun_pow 2).sub_const 1).mul hdim)
  have h1v : (1 : ℂ) = ⟨1, 0⟩ := rfl
  have hIv : Complex.I = ⟨0, 1⟩ := rfl
  rw [h1v, hIv, fderiv_eq_of_hasDerivAt_line hFd (hFl 1 0),
    fderiv_eq_of_hasDerivAt_line hFd (hFl 0 1), fderiv_eq_of_hasDerivAt_line hSd (hSl 1 0),
    fderiv_eq_of_hasDerivAt_line hSd (hSl 0 1)]
  -- the Jacobian in the polar frame
  clear_value c s G h x y r
  have hK : (-(2 * ((1 * r - x * (1 * c + 0 * s)) / r ^ 2)) * h + G * (2 * r * (1 * c + 0 * s))) *
      (-(2 * ((0 * r - x * (0 * c + 1 * s)) / r ^ 2)) * 2 -
        (2 * r * (0 * c + 1 * s) * s + h * ((1 * r - y * (0 * c + 1 * s)) / r ^ 2))) -
      (-(2 * ((0 * r - x * (0 * c + 1 * s)) / r ^ 2)) * h + G * (2 * r * (0 * c + 1 * s))) *
      (-(2 * ((1 * r - x * (1 * c + 0 * s)) / r ^ 2)) * 2 -
        (2 * r * (1 * c + 0 * s) * s + h * ((0 * r - y * (1 * c + 0 * s)) / r ^ 2))) =
      2 * G * (4 * s - h * c) + 4 * h * s ^ 2 := by
    have hx' : x = c * r := by rw [hc, div_mul_cancel₀ _ hr0.ne']
    have hy' : y = s * r := by rw [hs, div_mul_cancel₀ _ hr0.ne']
    rw [hx', hy']
    field_simp
    linear_combination -2 * h ^ 2 * hcs
  rw [hK]
  -- both vanish, so the sine is positive
  have hFG : G * h = ε := by simpa [sub_eq_zero, hG, hc, hh] using hF0
  have hSG : 2 * G = h * s := by
    have : G * 2 - h * s = 0 := by simpa [hG, hc, hs, hh] using hS0
    linarith
  have hhpos : 0 < h := by rw [hh]; nlinarith
  have hGpos : 0 < G := pos_of_mul_pos_left (hFG ▸ hε) hhpos.le
  have hspos : 0 < s := pos_of_mul_pos_right (by linarith : 0 < h * s) hhpos.le
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c < 1 := by linarith
  have key : (2 * G * (4 * s - h * c) + 4 * h * s ^ 2) * s = 8 * G * (1 - c) * (2 + c) := by
    linear_combination (2 * G * c - 4 * s ^ 2) * hSG + 16 * G * hcs + (-4) * G * c * hG
  refine (mul_pos_iff_of_pos_right hspos).1 ?_
  rw [key]
  exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)

end FloerLinks.Detection
