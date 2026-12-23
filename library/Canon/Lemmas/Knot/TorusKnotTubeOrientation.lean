/-
The tubes of the torus knots in the 3-sphere preserve orientation.
-/
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# The tubes of the torus knots preserve orientation

For the tube `Knot.TorusKnotTube.tube p q h k` of the torus knot `T(p, q)` in the 3-sphere, this
file computes the derivatives of the parametrization at the origin of `ℝ × ℂ` in the three
coordinate directions, and the determinant of the four vectors of `ℝ⁴` formed by the point of the
knot and these derivatives: it is `ε² (p² + q²) / 2`, in particular positive.  Hence the tube
preserves orientation, for the orientation of the 3-sphere as the boundary of the unit ball.

## Main results

* `Knot.TorusKnotTube.fderiv_tubeFun_zero_circle`, `Knot.TorusKnotTube.fderiv_tubeFun_zero_disc`:
  the derivatives of the tube at the origin.
* `Knot.TorusKnotTube.det_tubeFun_zero`: the value of the determinant.
* `Knot.TorusKnotTube.preservesOrientation_tube`: the tube preserves orientation.
* `Knot.TorusKnotTube.exists_isZeroFramed_preservesOrientation`: every torus knot has a
  zero-framed tube that preserves orientation.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot.TorusKnotTube

/-- The derivative of the tube at the origin in the direction of the core: the velocity
`(0, q, 0, p) / √2` of the knot. -/
theorem fderiv_tubeFun_zero_circle (p q k : ℤ) :
    fderiv ℝ (tubeFun p q k) 0 (1, 0) =
      torusPoint (1 / √2 * q) (1 / √2 * p) (π / 2) (π / 2) := by
  have h1 := hasDerivAt_comp_line (differentiableAt_tubeFun p q k 0) (1, 0)
  have h2 : HasDerivAt (fun s : ℝ => torusPoint (1 / √2) (1 / √2) ((q : ℝ) * s) ((p : ℝ) * s))
      (torusPoint (1 / √2 * q) (1 / √2 * p) ((q : ℝ) * 0 + π / 2) ((p : ℝ) * 0 + π / 2)) 0 := by
    have hq : HasDerivAt (fun s : ℝ => (q : ℝ) * s) q 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (q : ℝ)
    have hp : HasDerivAt (fun s : ℝ => (p : ℝ) * s) p 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p : ℝ)
    exact torusPoint.hasDerivAt hq hp
  have hfun : (fun s : ℝ => tubeFun p q k (0 + s • ((1 : ℝ), (0 : ℂ)))) =
      fun s : ℝ => torusPoint (1 / √2) (1 / √2) ((q : ℝ) * s) ((p : ℝ) * s) := by
    funext s
    have : (0 : ℝ × ℂ) + s • ((1 : ℝ), (0 : ℂ)) = (s, 0) := by ext <;> simp
    rw [this, tubeFun_zero]
  rw [hfun] at h1
  have h3 := h1.unique h2
  rw [h3]
  simp

/-- The derivative of the tube at the origin in a direction `b` of the disc. -/
theorem fderiv_tubeFun_zero_disc (p q k : ℤ) (b : ℂ) :
    fderiv ℝ (tubeFun p q k) 0 (0, b) =
      torusPoint (√2 / 2 * (eps p q * b.im)) (-(√2 / 2 * (eps p q * b.im))) 0 0 +
        torusPoint (-(√2 / 2 * (p * (eps p q * b.re)))) (√2 / 2 * (q * (eps p q * b.re)))
          (π / 2) (π / 2) := by
  have h1 := hasDerivAt_comp_line (differentiableAt_tubeFun p q k 0) (0, b)
  -- the curve in the coordinates of the sphere near the Clifford torus
  have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), bend p q k (0, s • b))) (0, eps p q • b) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_bend_line p q k b)
  have hpol : HasFDerivAt (polar p q) (fderiv ℝ (polar p q) 0)
      ((0 : ℝ), bend p q k (0, (0 : ℝ) • b)) := by
    have : ((0 : ℝ), bend p q k (0, (0 : ℝ) • b)) = (0 : ℝ × ℂ) := by
      rw [zero_smul, bend_zero]; rfl
    rw [this]
    exact (((contDiff_polar p q).differentiable (by simp)) 0).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => polar p q ((0 : ℝ), bend p q k (0, s • b)))
      (fderiv ℝ (polar p q) 0 (0, eps p q • b)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := polar p q)
      (f := fun s : ℝ => ((0 : ℝ), bend p q k (0, s • b))) (0 : ℝ) hpol hγ
  have hfun : (fun s : ℝ => tubeFun p q k (0 + s • ((0 : ℝ), b))) =
      fun s : ℝ => polar p q ((0 : ℝ), bend p q k (0, s • b)) := by
    funext s
    have : (0 : ℝ × ℂ) + s • ((0 : ℝ), b) = (0, s • b) := by ext <;> simp
    rw [this, tubeFun_eq_polar]
  rw [hfun] at h1
  rw [h1.unique h2]
  have h3 := hasDerivAt_comp_line (((contDiff_polar p q).differentiable (by simp)) 0)
    ((0 : ℝ), eps p q • b)
  have h4 := hasDerivAt_polar_line p q 0 ((0 : ℝ), eps p q • b)
  rw [h3.unique h4]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- At the origin the determinant of the point of the tube and its derivatives in the directions
`(1, 0)`, `(0, 1)` and `(0, i)` is `ε² (p² + q²) / 2`. -/
theorem det_tubeFun_zero (p q k : ℤ) :
    (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
      (![tubeFun p q k 0, fderiv ℝ (tubeFun p q k) 0 (1, 0), fderiv ℝ (tubeFun p q k) 0 (0, 1),
        fderiv ℝ (tubeFun p q k) 0 (0, Complex.I)] a) b).det =
      eps p q ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / 2 := by
  have h0 : tubeFun p q k 0 = torusPoint (1 / √2) (1 / √2) 0 0 := by
    have h := tubeFun_zero p q k 0
    rw [mul_zero, mul_zero] at h
    exact h
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Tube.det_rows, h0, fderiv_tubeFun_zero_circle, fderiv_tubeFun_zero_disc,
    fderiv_tubeFun_zero_disc]
  simp only [PiLp.add_apply, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  ring_nf

/-- At the origin the determinant of the point of the tube and its three derivatives is
positive. -/
theorem det_tubeFun_zero_pos {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℤ) :
    0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
      (![tubeFun p q k 0, fderiv ℝ (tubeFun p q k) 0 (1, 0), fderiv ℝ (tubeFun p q k) 0 (0, 1),
        fderiv ℝ (tubeFun p q k) 0 (0, Complex.I)] a) b).det := by
  rw [det_tubeFun_zero]
  have hε := eps_pos p q
  have hN : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases hpq with h0 | h0
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
  positivity

/-- The tubes of the torus knots preserve orientation, for the standard orientation of the
3-sphere. -/
theorem preservesOrientation_tube (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    (tube p q h k).PreservesOrientation (Manifold.sphereOrientation 3) :=
  (Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun _ =>
    ⟨0, det_tubeFun_zero_pos (ne_zero_or_ne_zero_of_gcd_eq_one h) k⟩

/-- Every torus knot in the 3-sphere has a zero-framed tube that preserves orientation: the tube
twisted `-(p q)` times with respect to the Clifford torus. -/
theorem exists_isZeroFramed_preservesOrientation (p q : ℤ) (h : Int.gcd p q = 1) :
    ∃ T : Tube (torusKnot p q h),
      T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) :=
  ⟨tube p q h (-(p * q)), isZeroFramed_tube p q h, preservesOrientation_tube p q h _⟩

end Knot.TorusKnotTube
