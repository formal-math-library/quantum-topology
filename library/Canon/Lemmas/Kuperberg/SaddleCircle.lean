/-
A quartic surface of `ℝ³` with a saddle on a circle of a paraboloid, and a chart of the saddle.
-/
import Canon.Lemmas.Kuperberg.ParaboloidCircle

/-!
# A quartic surface with a saddle on a circle of the paraboloid

Elementary analysis on `ℝ³ = EuclideanSpace ℝ (Fin 3)` for the examples of framed Heegaard
diagrams. Nothing here depends on the definitions of that theory.

Let `q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`. The quartic term and its gradient vanish
on the circle of radius `1` around `(-1, 0)`, so that along this circle the surface `x₀ = q`
touches the paraboloid `x₀ = (x₁² + x₂²) / 2` to second order; at the origin, a point of the
circle, it has a saddle.

* The derivatives of `x₀ - q (x₁, x₂)` along the coordinate directions.
* The map `v ↦ (v₂ + q (v₀ / 4, v₁ / 4), v₀ / 4, v₁ / 4)`, which takes the plane `v₂ = 0` to the
  surface: it is smooth and injective, and its Jacobian determinant is positive.
* Within the distance `1 / 4` of the origin `q` has no critical point but the origin, and on the
  circle of radius `1 / 4` its gradient, turned back by the direction `(-cos t, sin t)`, keeps a
  positive first coordinate; its argument is continuous.
-/

open scoped ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-! ### The quartic surface -/

/-- The differential of the function `x₀ - (x₁² + x₂²) / 2 + (x₁² + x₂² + 2 x₁)² / 4` on `ℝ³`. -/
theorem hasFDerivAt_quarticSaddle (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (-p 1 + (p 1 ^ 2 + p 2 ^ 2 + 2 * p 1) * (p 1 + 1)) •
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (-p 2 + (p 1 ^ 2 + p 2 ^ 2 + 2 * p 1) * p 2) •
          (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      p := by
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have hs := (h1.pow 2).add (h2.pow 2)
  have hu := hs.add (h1.const_mul 2)
  have h := (h0.sub (hs.const_mul (1 / 2 : ℝ))).add ((hu.pow 2).const_mul (1 / 4 : ℝ))
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq ?_
  · simp
    ring
  · filter_upwards with v
    simp
    ring

/-- The derivatives of `x₀ - (x₁² + x₂²) / 2 + (x₁² + x₂² + 2 x₁)² / 4` along the coordinate
directions of `ℝ³` are `(1, -x₁ + u (x₁ + 1), -x₂ + u x₂)` with `u = x₁² + x₂² + 2 x₁`. -/
theorem fderiv_quarticSaddle_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4) p
      (EuclideanSpace.single i 1) =
      ![1, -p 1 + (p 1 ^ 2 + p 2 ^ 2 + 2 * p 1) * (p 1 + 1),
        -p 2 + (p 1 ^ 2 + p 2 ^ 2 + 2 * p 1) * p 2] i := by
  rw [(hasFDerivAt_quarticSaddle p).fderiv]
  fin_cases i <;> simp

/-! ### A chart which straightens the quartic surface at its saddle -/

/-- The derivative of the map
`v ↦ (v₂ + q (v₀ / 4, v₁ / 4), v₀ / 4, v₁ / 4)` of `ℝ³`, where
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`. -/
theorem hasFDerivAt_quarticChart (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3)))
      (Matrix.toLpLin 2 2
        !![(p 0 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 0 / 4 + 1)) / 4,
          (p 1 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 1 / 4)) / 4, 1;
        1 / 4, 0, 0; 0, 1 / 4, 0]).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hx := h0.const_mul (1 / 4 : ℝ)
  have hy := h1.const_mul (1 / 4 : ℝ)
  have hs := (hx.pow 2).add (hy.pow 2)
  have hu := hs.add (hx.const_mul 2)
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h := h2.add ((hs.const_mul (1 / 2 : ℝ)).sub ((hu.pow 2).const_mul (1 / 4 : ℝ)))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      ring
    · filter_upwards with v
      simp
      ring
  · refine (hx.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    · filter_upwards with v
      simp
      ring
  · refine (hy.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    · filter_upwards with v
      simp
      ring

/-- The Jacobian determinant of the chart of the quartic surface is positive. -/
theorem det_fderiv_quarticChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) p).det := by
  rw [(hasFDerivAt_quarticChart p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2
      !![(p 0 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 0 / 4 + 1)) / 4,
          (p 1 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 1 / 4)) / 4, 1;
        1 / 4, 0, 0; 0, 1 / 4, 0]).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2
        !![(p 0 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 0 / 4 + 1)) / 4,
          (p 1 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 1 / 4)) / 4, 1;
        1 / 4, 0, 0; 0, 1 / 4, 0] := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

/-- The first coordinates of the images of the first two coordinate directions under the
derivative of the chart of the quartic surface at `p`. -/
theorem fderiv_quarticChart_single (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) p
        (EuclideanSpace.single 0 1) 0 =
        (p 0 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 0 / 4 + 1)) / 4 ∧
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) p
        (EuclideanSpace.single 1 1) 0 =
        (p 1 / 4 - ((p 0 / 4) ^ 2 + (p 1 / 4) ^ 2 + 2 * (p 0 / 4)) * (p 1 / 4)) / 4 := by
  rw [(hasFDerivAt_quarticChart p).fderiv]
  constructor <;> simp [Matrix.toLpLin_apply]

/-- The chart of the quartic surface is smooth. -/
theorem contDiff_quarticChart :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) := by
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ)) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ)) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ)) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hx := h0.div_const 4
  have hy := h1.div_const 4
  have hs := (hx.pow 2).add (hy.pow 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (h2.add (hs.div_const 2)).sub (((hs.add (contDiff_const.mul hx)).pow 2).div_const 4)
  · simpa using hx
  · simpa using hy

/-- The chart of the quartic surface is injective. -/
theorem quarticChart_injective :
    Function.Injective (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) := by
  intro v w h
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp at e0 e1 e2
  have e1' : v 0 = w 0 := by linarith
  have e2' : v 1 = w 1 := by linarith
  ext i
  fin_cases i
  · exact e1'
  · exact e2'
  · simp
    rw [e1', e2'] at e0
    linarith

/-! ### The zeros of the gradient near the saddle, and its angle around a small circle -/

/-- Within the distance `1 / 4` of the origin the function
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4` has no critical point but the origin. -/
theorem eq_zero_of_quarticSaddle_gradient_eq_zero {x y : ℝ} (hd : x ^ 2 + y ^ 2 ≤ 1 / 16)
    (h1 : -x + (x ^ 2 + y ^ 2 + 2 * x) * (x + 1) = 0)
    (h2 : -y + (x ^ 2 + y ^ 2 + 2 * x) * y = 0) : x = 0 ∧ y = 0 := by
  have hx1 : x ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 4), sq_nonneg y]
  have hx2 : -(1 / 4) ≤ x := by nlinarith [sq_nonneg (x + 1 / 4), sq_nonneg y]
  have hy : y = 0 := by
    have e : y * (x ^ 2 + y ^ 2 + 2 * x - 1) = 0 := by linarith
    rcases mul_eq_zero.1 e with h | h
    · exact h
    · nlinarith
  subst hy
  have e : x * (x ^ 2 + 3 * x + 1) = 0 := by linarith
  rcases mul_eq_zero.1 e with h | h
  · exact ⟨h, rfl⟩
  · nlinarith

/-- On the circle of radius `1 / 4` around the origin, the gradient of
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`, turned back by the direction
`(-cos t, sin t)` of the gradient of the saddle `(y² - x²) / 2`, has a positive first
coordinate. Here `X` and `Y` are the derivatives of `(v₀, v₁) ↦ q (v₀ / 4, v₁ / 4)` at
`(cos t, sin t)`. -/
theorem quarticChart_turned_pos (t : ℝ) :
    0 < -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.cos t +
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.sin t := by
  have hcs := Real.sin_sq_add_cos_sq t
  have hc1 := Real.cos_le_one t
  have hc2 := Real.neg_one_le_cos t
  set c := Real.cos t
  set s := Real.sin t
  have e : -((c / 4 - ((c / 4) ^ 2 + (s / 4) ^ 2 + 2 * (c / 4)) * (c / 4 + 1)) / 4) * c +
      (s / 4 - ((c / 4) ^ 2 + (s / 4) ^ 2 + 2 * (c / 4)) * (s / 4)) / 4 * s =
      (16 * c ^ 3 + 2 * c ^ 2 - 4 * c + 15) / 256 := by
    linear_combination ((7 / 8 + c ^ 2 / 8 - c / 4 - (s ^ 2 + c ^ 2 - 1) / 16) / 16) * hcs
  rw [e]
  have h3 : 0 ≤ (1 + c) * (16 * c ^ 2 - 14 * c + 10) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (c - 7 / 16)])
  nlinarith

/-- The vector of the previous lemma depends continuously on `t`, and so does its
argument. -/
theorem continuous_quarticChart_arg : Continuous fun t : ℝ =>
    Complex.arg ⟨-((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.cos t +
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.sin t,
      -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.sin t -
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.cos t⟩ := by
  have hc : Continuous fun t : ℝ =>
      (⟨-((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.cos t +
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.sin t,
      -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.sin t -
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.cos t⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
    (Or.inl (quarticChart_turned_pos t)))).comp hc.continuousAt

end Kuperberg
