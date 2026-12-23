/-
The orientation of the standard tubes of the great circle in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeFrame

/-!
# The standard tubes of the great circle preserve orientation

For the `k` times twisted tube `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of the great circle of
the 3-sphere, this file computes the derivatives in the three coordinate directions of `ℝ × ℂ`
and the determinant of the four vectors of `ℝ⁴` formed by a point of the tube and these three
derivatives: it is `(1 + |w|²)⁻²`, in particular positive.

## Main results

* `Knot.SphereTube.fderiv_tubeFun_circle`, `fderiv_tubeFun_disc`: the derivatives of the tube.
* `Knot.SphereTube.det_tubeFun`: the value of the determinant.
* `Knot.SphereTube.frameDet_tube`: the same for the tubes `Knot.SphereTube.tube k`, as a frame
  determinant `Knot.Tube.frameDet`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.SphereTube

/-- A coordinate of the derivative of a differentiable map `f : ℝ × ℂ → ℝ⁴` in the direction `v`
is the derivative at `0` of that coordinate of `f` along the line `s ↦ x + s v`. -/
theorem hasDerivAt_line {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} {x : ℝ × ℂ}
    (hf : DifferentiableAt ℝ f x) (v : ℝ × ℂ) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => f (x + s • v) i) (fderiv ℝ f x v i) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt 0 hline
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1

/-- The twisted coordinate along a line in the circle direction. -/
theorem hasDerivAt_twist_circle (k : ℤ) (x : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => twist k (x.1 + s, x.2)) ((k : ℂ) * Complex.I * twist k x) 0 := by
  unfold twist
  have h1 : HasDerivAt (fun s : ℝ => (k : ℂ) * ((x.1 + s : ℝ) : ℂ) * Complex.I)
      ((k : ℂ) * Complex.I) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => ((x.1 + s : ℝ) : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add x.1).ofReal_comp
    simpa using (h2.const_mul (k : ℂ)).mul_const Complex.I
  have h3 := (h1.cexp).mul_const x.2
  simp only [add_zero] at h3
  exact h3.congr_deriv (by ring)

/-- The derivative of the tube in the direction of the circle coordinate. -/
theorem fderiv_tubeFun_circle (k : ℤ) (x : ℝ × ℂ) :
    fderiv ℝ (tubeFun k) x (1, 0) 0 = (rho x)⁻¹ * -Real.sin x.1 ∧
    fderiv ℝ (tubeFun k) x (1, 0) 1 = (rho x)⁻¹ * Real.cos x.1 ∧
    fderiv ℝ (tubeFun k) x (1, 0) 2 = (rho x)⁻¹ * (-(k : ℝ) * (twist k x).im) ∧
    fderiv ℝ (tubeFun k) x (1, 0) 3 = (rho x)⁻¹ * ((k : ℝ) * (twist k x).re) := by
  have hf : DifferentiableAt ℝ (tubeFun k) x := ((contDiff_tubeFun k).differentiable (by simp)) x
  have hx : ∀ s : ℝ, x + s • ((1 : ℝ), (0 : ℂ)) = (x.1 + s, x.2) := fun s => by
    ext <;> simp
  have hρ : ∀ s : ℝ, rho (x.1 + s, x.2) = rho x := fun s => rfl
  have htw := hasDerivAt_twist_circle k x
  have hre : HasDerivAt (fun s : ℝ => (twist k (x.1 + s, x.2)).re)
      (((k : ℂ) * Complex.I * twist k x).re) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htw
  have him : HasDerivAt (fun s : ℝ => (twist k (x.1 + s, x.2)).im)
      (((k : ℂ) * Complex.I * twist k x).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 htw
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (x.1 + s)) (-Real.sin x.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x.1).cos
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (x.1 + s)) (Real.cos x.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x.1).sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hasDerivAt_line hf (1, 0) 0
    simp only [hx, tubeFun_apply_zero, hρ] at h
    exact h.unique (hcos.const_mul _)
  · have h := hasDerivAt_line hf (1, 0) 1
    simp only [hx, tubeFun_apply_one, hρ] at h
    exact h.unique (hsin.const_mul _)
  · have h := hasDerivAt_line hf (1, 0) 2
    simp only [hx, tubeFun_apply_two, hρ] at h
    have h' := hre.const_mul (rho x)⁻¹
    rw [h.unique h']
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  · have h := hasDerivAt_line hf (1, 0) 3
    simp only [hx, tubeFun_apply_three, hρ] at h
    have h' := him.const_mul (rho x)⁻¹
    rw [h.unique h']
    congr 1
    simp [Complex.mul_re, Complex.mul_im]

/-- The derivative of the tube in a direction `b` of the disc coordinate: there is a real number
`c`, the derivative of the normalising factor, such that the derivative is `c` times the point
before normalisation plus the normalised derivative of the twisted coordinate. -/
theorem fderiv_tubeFun_disc (k : ℤ) (x : ℝ × ℂ) (b : ℂ) :
    ∃ c : ℝ,
      fderiv ℝ (tubeFun k) x (0, b) 0 = c * Real.cos x.1 ∧
      fderiv ℝ (tubeFun k) x (0, b) 1 = c * Real.sin x.1 ∧
      fderiv ℝ (tubeFun k) x (0, b) 2 = c * (twist k x).re + (rho x)⁻¹ * (twist k (x.1, b)).re ∧
      fderiv ℝ (tubeFun k) x (0, b) 3 = c * (twist k x).im + (rho x)⁻¹ * (twist k (x.1, b)).im := by
  have hf : DifferentiableAt ℝ (tubeFun k) x := ((contDiff_tubeFun k).differentiable (by simp)) x
  have hx : ∀ s : ℝ, x + s • ((0 : ℝ), b) = (x.1, x.2 + s • b) := fun s => by
    ext <;> simp
  -- the normalising factor along the line
  have hline : HasDerivAt (fun s : ℝ => ((x.1, x.2 + s • b) : ℝ × ℂ)) (0, b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x.2 + s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x.2
    exact (hasDerivAt_const (0 : ℝ) x.1).prodMk h1
  have hrd : DifferentiableAt ℝ (fun p : ℝ × ℂ => (rho p)⁻¹) x :=
    ((contDiff_rho.inv fun p => (rho_pos p).ne').differentiable (by simp)) x
  have hr : HasDerivAt (fun s : ℝ => (rho (x.1, x.2 + s • b))⁻¹)
      (fderiv ℝ (fun p : ℝ × ℂ => (rho p)⁻¹) x (0, b)) 0 := by
    have hrd' : HasFDerivAt (fun p : ℝ × ℂ => (rho p)⁻¹)
        (fderiv ℝ (fun p : ℝ × ℂ => (rho p)⁻¹) x) ((x.1, x.2 + (0 : ℝ) • b) : ℝ × ℂ) := by
      simpa using hrd.hasFDerivAt
    exact hrd'.comp_hasDerivAt 0 hline
  set c : ℝ := fderiv ℝ (fun p : ℝ × ℂ => (rho p)⁻¹) x (0, b) with hc
  have hr0 : (rho (x.1, x.2 + (0 : ℝ) • b))⁻¹ = (rho x)⁻¹ := by simp
  -- the twisted coordinate along the line
  have htw : HasDerivAt (fun s : ℝ => twist k (x.1, x.2 + s • b)) (twist k (x.1, b)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x.2 + s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x.2
    exact h1.const_mul (Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I))
  have htw0 : twist k (x.1, x.2 + (0 : ℝ) • b) = twist k x := by simp
  have hre : HasDerivAt (fun s : ℝ => (twist k (x.1, x.2 + s • b)).re) (twist k (x.1, b)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htw
  have him : HasDerivAt (fun s : ℝ => (twist k (x.1, x.2 + s • b)).im) (twist k (x.1, b)).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 htw
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have h := hasDerivAt_line hf (0, b) 0
    simp only [hx, tubeFun_apply_zero] at h
    exact h.unique (hr.mul_const _)
  · have h := hasDerivAt_line hf (0, b) 1
    simp only [hx, tubeFun_apply_one] at h
    exact h.unique (hr.mul_const _)
  · have h := hasDerivAt_line hf (0, b) 2
    simp only [hx, tubeFun_apply_two] at h
    have h' := hr.mul hre
    rw [hr0, htw0] at h'
    exact h.unique h'
  · have h := hasDerivAt_line hf (0, b) 3
    simp only [hx, tubeFun_apply_three] at h
    have h' := hr.mul him
    rw [hr0, htw0] at h'
    exact h.unique h'

/-- The determinant of the four vectors of `ℝ⁴` formed by a point of the `k` times twisted tube
and its derivatives in the directions `(1, 0)`, `(0, 1)` and `(0, i)` of `ℝ × ℂ` is
`(1 + |w|²)⁻²`. -/
theorem det_tubeFun (k : ℤ) (x : ℝ × ℂ) :
    (Matrix.of fun (a b : Fin 4) =>
      (![tubeFun k x, fderiv ℝ (tubeFun k) x (1, 0), fderiv ℝ (tubeFun k) x (0, 1),
        fderiv ℝ (tubeFun k) x (0, Complex.I)] a) b).det = ((rho x)⁻¹) ^ 4 := by
  obtain ⟨h10, h11, h12, h13⟩ := fderiv_tubeFun_circle k x
  obtain ⟨c, h20, h21, h22, h23⟩ := fderiv_tubeFun_disc k x 1
  obtain ⟨d, h30, h31, h32, h33⟩ := fderiv_tubeFun_disc k x Complex.I
  rw [Tube.det_rows, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, tubeFun_apply_zero,
    tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three]
  have hE : ∀ z : ℂ, twist k (x.1, z) = Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I) * z :=
    fun z => rfl
  have harg : (k : ℂ) * (x.1 : ℂ) * Complex.I = (((k : ℝ) * x.1 : ℝ) : ℂ) * Complex.I := by
    push_cast; exact rfl
  have hEre : (Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I)).re = Real.cos ((k : ℝ) * x.1) := by
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hEim : (Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I)).im = Real.sin ((k : ℝ) * x.1) := by
    rw [harg, Complex.exp_ofReal_mul_I_im]
  have h1re : (twist k (x.1, (1 : ℂ))).re = Real.cos ((k : ℝ) * x.1) := by
    rw [hE, mul_one, hEre]
  have h1im : (twist k (x.1, (1 : ℂ))).im = Real.sin ((k : ℝ) * x.1) := by
    rw [hE, mul_one, hEim]
  have hIre : (twist k (x.1, Complex.I)).re = -Real.sin ((k : ℝ) * x.1) := by
    rw [hE, Complex.mul_I_re, hEim]
  have hIim : (twist k (x.1, Complex.I)).im = Real.cos ((k : ℝ) * x.1) := by
    rw [hE, Complex.mul_I_im, hEre]
  rw [h1re, h1im, hIre, hIim]
  have e1 := Real.cos_sq_add_sin_sq x.1
  have e2 := Real.cos_sq_add_sin_sq ((k : ℝ) * x.1)
  linear_combination ((rho x)⁻¹) ^ 4 * (Real.cos ((k : ℝ) * x.1) ^ 2 + Real.sin ((k : ℝ) * x.1) ^ 2)
    * e1 + ((rho x)⁻¹) ^ 4 * e2

/-- The determinant of `det_tubeFun` is positive. -/
theorem det_tubeFun_pos (k : ℤ) (x : ℝ × ℂ) :
    0 < (Matrix.of fun (a b : Fin 4) =>
      (![tubeFun k x, fderiv ℝ (tubeFun k) x (1, 0), fderiv ℝ (tubeFun k) x (0, 1),
        fderiv ℝ (tubeFun k) x (0, Complex.I)] a) b).det := by
  rw [det_tubeFun]
  exact pow_pos (inv_pos.2 (rho_pos x)) 4

/-- The frame determinant of the `k` times twisted tube of the great circle at the point `(t, w)`
is `(1 + |w|²)⁻²`. -/
theorem frameDet_tube (k : ℤ) (i : Fin 1) (x : ℝ × ℂ) :
    Tube.frameDet (fun p => (tube k i p : EuclideanSpace ℝ (Fin 4))) x =
      (1 + ‖x.2‖ ^ 2)⁻¹ ^ 2 := by
  have h : (fun p => (tube k i p : EuclideanSpace ℝ (Fin 4))) = tubeFun k := rfl
  rw [h]
  unfold Tube.frameDet
  rw [det_tubeFun, ← rho_sq x]
  ring

/-- The frame determinant of the standard tubes of the great circle is positive. -/
theorem frameDet_tube_pos (k : ℤ) (i : Fin 1) (x : ℝ × ℂ) :
    0 < Tube.frameDet (fun p => (tube k i p : EuclideanSpace ℝ (Fin 4))) x := by
  rw [frameDet_tube]
  positivity

end Knot.SphereTube
