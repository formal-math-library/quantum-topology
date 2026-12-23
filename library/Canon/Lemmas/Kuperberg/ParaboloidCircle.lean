/-
Quadrics of `ℝ³`, a circle on a paraboloid, a chart of a saddle, and continuous angles of loops
of plane vectors.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A circle on a paraboloid and a chart of a saddle

Elementary analysis on `ℝ³ = EuclideanSpace ℝ (Fin 3)` for the examples of framed Heegaard
diagrams. Nothing here depends on the definitions of that theory.

* The derivatives along the coordinate directions of the functions `x₀ - (x₁² + x₂²) / 2`,
  `(x₁² + x₂²) / 2 - x₀` and `x₀ - (x₁² - x₂²) / 2`.
* The circle `z ↦ (1 - Re z, Re z - 1, Im z)`, which lies on the paraboloid
  `x₀ = (x₁² + x₂²) / 2` and passes through its vertex: its velocity at the angle `s` is
  `(sin s, -sin s, cos s)`.
* The function `s ↦ arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π`: it is continuous on
  the open interval from `0` to `2π`, tends to `0` at `0` and to `1 / 2` at `2π`.
* The map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)`, which takes the plane `v₂ = 0` to the saddle
  `x₀ = (x₁² - x₂²) / 2`: it is smooth and injective, and its Jacobian determinant is `1`.
* A continuous integer-valued function on the line is constant, and the loop of vectors
  `(cos s, -sin s)` turns once clockwise.
-/

open scoped ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-! ### Three quadrics -/

/-- The differential of the function `a x₀ + b x₁² + c x₂²` on `ℝ³`. -/
theorem hasFDerivAt_quadric (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => a * v 0 + b * v 1 ^ 2 + c * v 2 ^ 2)
      (a • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * b * p 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * c * p 2) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      p := by
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h := ((h0.const_mul a).add ((h1.pow 2).const_mul b)).add ((h2.pow 2).const_mul c)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- The derivatives of the function `a x₀ + b x₁² + c x₂²` on `ℝ³` along the coordinate
directions are `(a, 2 b x₁, 2 c x₂)`. -/
theorem fderiv_quadric_single (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => a * v 0 + b * v 1 ^ 2 + c * v 2 ^ 2) p
      (EuclideanSpace.single i 1) = ![a, 2 * b * p 1, 2 * c * p 2] i := by
  rw [(hasFDerivAt_quadric a b c p).fderiv]
  fin_cases i <;> simp

/-- The derivatives of `x₀ - (x₁² + x₂²) / 2` along the coordinate directions of `ℝ³` are
`(1, -x₁, -x₂)`. -/
theorem fderiv_paraboloid_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2) p
      (EuclideanSpace.single i 1) = ![1, -p 1, -p 2] i := by
  have e : (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2) =
      fun v => 1 * v 0 + (-1 / 2) * v 1 ^ 2 + (-1 / 2) * v 2 ^ 2 := by
    funext v
    ring
  rw [e, fderiv_quadric_single]
  congr 1
  norm_num

/-- The derivatives of `(x₁² + x₂²) / 2 - x₀` along the coordinate directions of `ℝ³` are
`(-1, x₁, x₂)`. -/
theorem fderiv_neg_paraboloid_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => (v 1 ^ 2 + v 2 ^ 2) / 2 - v 0) p
      (EuclideanSpace.single i 1) = ![-1, p 1, p 2] i := by
  have e : (fun v : EuclideanSpace ℝ (Fin 3) => (v 1 ^ 2 + v 2 ^ 2) / 2 - v 0) =
      fun v => (-1) * v 0 + (1 / 2) * v 1 ^ 2 + (1 / 2) * v 2 ^ 2 := by
    funext v
    ring
  rw [e, fderiv_quadric_single]
  congr 1
  norm_num

/-- The derivatives of `x₀ - (x₁² - x₂²) / 2` along the coordinate directions of `ℝ³` are
`(1, -x₁, x₂)`. -/
theorem fderiv_saddle_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2) p
      (EuclideanSpace.single i 1) = ![1, -p 1, p 2] i := by
  have e : (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2) =
      fun v => 1 * v 0 + (-1 / 2) * v 1 ^ 2 + (1 / 2) * v 2 ^ 2 := by
    funext v
    ring
  rw [e, fderiv_quadric_single]
  congr 1
  norm_num

/-! ### A circle on the paraboloid -/

/-- The point at the angle `s` of the circle `z ↦ (1 - Re z, Re z - 1, Im z)` of `ℝ³`. -/
theorem paraboloidCircle_exp (s : ℝ) :
    (!₂[1 - ((Circle.exp s : Circle) : ℂ).re, ((Circle.exp s : Circle) : ℂ).re - 1,
      ((Circle.exp s : Circle) : ℂ).im] : EuclideanSpace ℝ (Fin 3)) =
      !₂[1 - Real.cos s, Real.cos s - 1, Real.sin s] := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the circle `z ↦ (1 - Re z, Re z - 1, Im z)` of `ℝ³` at the angle `τ` is
`(sin τ, -sin τ, cos τ)`. -/
theorem hasDerivAt_paraboloidCircle (τ : ℝ) :
    HasDerivAt (fun s : ℝ => (!₂[1 - ((Circle.exp s : Circle) : ℂ).re,
        ((Circle.exp s : Circle) : ℂ).re - 1, ((Circle.exp s : Circle) : ℂ).im] :
        EuclideanSpace ℝ (Fin 3)))
      !₂[Real.sin τ, -Real.sin τ, Real.cos τ] τ := by
  simp only [paraboloidCircle_exp]
  have h : HasDerivAt (fun s : ℝ => ![1 - Real.cos s, Real.cos s - 1, Real.sin s])
      ![Real.sin τ, -Real.sin τ, Real.cos τ] τ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (Real.hasDerivAt_cos τ).const_sub 1
    · simpa using (Real.hasDerivAt_cos τ).sub_const 1
    · simpa using Real.hasDerivAt_sin τ
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 =>
    ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h

/-- The circle `z ↦ (1 - Re z, Re z - 1, Im z)` of `ℝ³` is a smooth closed curve. -/
theorem contDiff_paraboloidCircle :
    ContDiff ℝ ∞ (fun s : ℝ => (!₂[1 - ((Circle.exp s : Circle) : ℂ).re,
        ((Circle.exp s : Circle) : ℂ).re - 1, ((Circle.exp s : Circle) : ℂ).im] :
        EuclideanSpace ℝ (Fin 3))) := by
  simp only [paraboloidCircle_exp]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_const.sub Real.contDiff_cos
  · simpa using Real.contDiff_cos.sub contDiff_const
  · simpa using Real.contDiff_sin

/-! ### The rotation of the tangent of the circle -/

/-- Strictly between `0` and `2π` the cosine is not `1`. -/
theorem one_sub_cos_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (2 * π)) : 1 - Real.cos s ≠ 0 := by
  intro h0
  have h1 : Real.cos s = 1 := by linarith
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, Real.pi_pos]) hs.2] at h1
  exact hs.1.ne' h1

/-- Strictly between `0` and `2π` the vector `(sin s · √(3 - 2 cos s), 1 - cos s)` is a positive
multiple of `(cos (s / 2) · √(3 - 2 cos s), sin (s / 2))`, so the two have the same argument. -/
theorem arg_paraboloidRotation {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (2 * π)) :
    Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ =
      Complex.arg ⟨Real.cos (s / 2) * Real.sqrt (3 - 2 * Real.cos s), Real.sin (s / 2)⟩ := by
  have hpos : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  have hs2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hc2 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have e : (⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ : ℂ) =
      ((2 * Real.sin (s / 2) : ℝ) : ℂ) *
        ⟨Real.cos (s / 2) * Real.sqrt (3 - 2 * Real.cos s), Real.sin (s / 2)⟩ := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      show Real.sin s * Real.sqrt (3 - 2 * Real.cos s) = _
      rw [hs2]
      ring
    · rw [Complex.im_ofReal_mul]
      show 1 - Real.cos s = 2 * Real.sin (s / 2) * Real.sin (s / 2)
      rw [hc2]
      linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (s / 2)
  rw [e, Complex.arg_real_mul _ (by linarith)]

/-- The vector `(cos (s / 2) · √(3 - 2 cos s), sin (s / 2))` depends continuously on `s`. -/
theorem continuous_paraboloidRotation_aux : Continuous fun s : ℝ =>
    (⟨Real.cos (s / 2) * Real.sqrt (3 - 2 * Real.cos s), Real.sin (s / 2)⟩ : ℂ) := by
  have e : (fun s : ℝ =>
      (⟨Real.cos (s / 2) * Real.sqrt (3 - 2 * Real.cos s), Real.sin (s / 2)⟩ : ℂ)) =
      fun s : ℝ => ((Real.cos (s / 2) * Real.sqrt (3 - 2 * Real.cos s) : ℝ) : ℂ) +
        ((Real.sin (s / 2) : ℝ) : ℂ) * Complex.I := funext fun s => Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

/-- The function `s ↦ arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π` is continuous on the
open interval from `0` to `2π`. -/
theorem continuousOn_paraboloidRotation :
    ContinuousOn (fun s : ℝ =>
      Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ / (2 * π))
      (Ioo 0 (2 * π)) := by
  have hc : Continuous fun s : ℝ =>
      (⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ : ℂ) := by
    have e : (fun s : ℝ => (⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ : ℂ)) =
        fun s : ℝ => ((Real.sin s * Real.sqrt (3 - 2 * Real.cos s) : ℝ) : ℂ) +
          ((1 - Real.cos s : ℝ) : ℂ) * Complex.I := funext fun s => Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  intro s hs
  have hmem : (⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ : ℂ) ∈
      Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inr (one_sub_cos_ne_zero hs)
  have h1 : ContinuousAt (fun t : ℝ =>
      Complex.arg ⟨Real.sin t * Real.sqrt (3 - 2 * Real.cos t), 1 - Real.cos t⟩) s :=
    ContinuousAt.comp (g := Complex.arg)
      (f := fun t : ℝ => (⟨Real.sin t * Real.sqrt (3 - 2 * Real.cos t), 1 - Real.cos t⟩ : ℂ))
      (Complex.continuousAt_arg hmem) hc.continuousAt
  exact (h1.div_const _).continuousWithinAt

/-- The function `s ↦ arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π` tends to `0` at `0`
from the right. -/
theorem tendsto_paraboloidRotation_zero :
    Tendsto (fun s : ℝ =>
      Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ / (2 * π))
      (𝓝[>] 0) (𝓝 0) := by
  have hW0 : (⟨Real.cos (0 / 2) * Real.sqrt (3 - 2 * Real.cos 0), Real.sin (0 / 2)⟩ : ℂ) = 1 := by
    apply Complex.ext <;> norm_num
  have h1 : ContinuousAt (fun t : ℝ =>
      Complex.arg ⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩) 0 :=
    ContinuousAt.comp (g := Complex.arg)
      (f := fun t : ℝ =>
        (⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩ : ℂ))
      (by rw [hW0]; exact Complex.continuousAt_arg Complex.one_mem_slitPlane)
      continuous_paraboloidRotation_aux.continuousAt
  have h2 : Tendsto (fun t : ℝ =>
      Complex.arg ⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩ /
        (2 * π)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ =>
        Complex.arg ⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩ /
          (2 * π)) (𝓝 0)
        (𝓝 (Complex.arg ⟨Real.cos (0 / 2) * Real.sqrt (3 - 2 * Real.cos 0), Real.sin (0 / 2)⟩ /
          (2 * π))) := (h1.div_const (2 * π)).tendsto
    rw [hW0, Complex.arg_one, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * π)] with s hs
  rw [arg_paraboloidRotation hs]

/-- The function `s ↦ arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π` tends to `1 / 2` at
`2π` from the left. -/
theorem tendsto_paraboloidRotation_two_pi :
    Tendsto (fun s : ℝ =>
      Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ / (2 * π))
      (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have hW1 : (⟨Real.cos (2 * π / 2) * Real.sqrt (3 - 2 * Real.cos (2 * π)),
      Real.sin (2 * π / 2)⟩ : ℂ) = -1 := by
    have e : 2 * π / 2 = π := by ring
    rw [e, Real.cos_pi, Real.sin_pi, Real.cos_two_pi]
    apply Complex.ext <;> norm_num
  have hT : Tendsto (fun t : ℝ =>
      (⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩ : ℂ))
      (𝓝[<] (2 * π)) (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := continuous_paraboloidRotation_aux.continuousAt (x := 2 * π)
      rw [ContinuousAt, hW1] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * π)] with s hs
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])).le
  have h3 := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1)
    (by simp) (by simp)).comp hT
  have h4 : Tendsto (fun t : ℝ =>
      Complex.arg ⟨Real.cos (t / 2) * Real.sqrt (3 - 2 * Real.cos t), Real.sin (t / 2)⟩ /
        (2 * π)) (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
    have h := h3.div_const (2 * π)
    have e : π / (2 * π) = 1 / 2 := by
      field_simp
    rw [e] at h
    exact h
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * π)] with s hs
  rw [arg_paraboloidRotation hs]

/-- The function `s ↦ arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π` vanishes at `2π`,
where the vector is zero; so it is not continuous there from the left. -/
theorem paraboloidRotation_two_pi :
    Complex.arg ⟨Real.sin (2 * π) * Real.sqrt (3 - 2 * Real.cos (2 * π)),
      1 - Real.cos (2 * π)⟩ / (2 * π) = 0 := by
  have e : (⟨Real.sin (2 * π) * Real.sqrt (3 - 2 * Real.cos (2 * π)),
      1 - Real.cos (2 * π)⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [e, Complex.arg_zero, zero_div]

/-! ### A chart which straightens a saddle -/

/-- The derivative of the map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` of `ℝ³`. -/
theorem hasFDerivAt_saddleChart (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3)))
      (Matrix.toLpLin 2 2 !![p 0, -p 1, 1; 1, 0, 0; 0, 1, 0]).toContinuousLinearMap p := by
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
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h := h2.add (((h0.pow 2).sub (h1.pow 2)).mul_const (1 / 2 : ℝ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      ring
    · filter_upwards with v
      simp
      ring
  · refine h0.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · refine h1.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The Jacobian determinant of the map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` of `ℝ³` is
positive. -/
theorem det_fderiv_saddleChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3))) p).det := by
  rw [(hasFDerivAt_saddleChart p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 !![p 0, -p 1, 1; 1, 0, 0; 0, 1, 0]).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 !![p 0, -p 1, 1; 1, 0, 0; 0, 1, 0] := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

/-- The first coordinates of the images of the first two coordinate directions under the
derivative of the map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` of `ℝ³` at `p` are `p₀` and
`-p₁`. -/
theorem fderiv_saddleChart_single (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3))) p
        (EuclideanSpace.single 0 1) 0 = p 0 ∧
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3))) p
        (EuclideanSpace.single 1 1) 0 = -p 1 := by
  rw [(hasFDerivAt_saddleChart p).fderiv]
  constructor <;> simp [Matrix.toLpLin_apply]

/-- The map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` of `ℝ³` is smooth. -/
theorem contDiff_saddleChart :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3))) := by
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ)) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ)) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ)) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using h2.add (((h0.pow 2).sub (h1.pow 2)).div_const 2)
  · simpa using h0
  · simpa using h1

/-- The map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` of `ℝ³` is injective. -/
theorem saddleChart_injective :
    Function.Injective (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3))) := by
  intro v w h
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp at e0 e1 e2
  ext i
  fin_cases i
  · exact e1
  · exact e2
  · simp
    rw [e1, e2] at e0
    linarith

/-! ### Continuous angles -/

/-- A continuous real function on the line all of whose values are integers is constant. -/
theorem eq_of_continuous_of_forall_exists_intCast {b : ℝ → ℝ} (hb : Continuous b)
    (h : ∀ s, ∃ n : ℤ, b s = n) (s t : ℝ) : b s = b t := by
  by_contra hne
  obtain ⟨n, hn⟩ := h s
  obtain ⟨m, hm⟩ := h t
  have hnm : n ≠ m := by
    rintro rfl
    exact hne (hn.trans hm.symm)
  have hmem : ((min n m : ℤ) : ℝ) + 1 / 2 ∈ uIcc (b s) (b t) := by
    rw [hn, hm, mem_uIcc]
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · left
      rw [min_eq_left hlt.le]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      constructor <;> linarith
    · right
      rw [min_eq_right hlt.le]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      constructor <;> linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (hb.continuousOn (s := uIcc s t)) hmem
  obtain ⟨j, hj⟩ := h r
  rw [hj] at hr
  have h2 : (2 * j : ℝ) = 2 * (min n m : ℤ) + 1 := by linarith
  have h3 : 2 * j = 2 * min n m + 1 := by exact_mod_cast h2
  omega

/-- The loop of plane vectors `(cos s, -sin s)` turns once clockwise: if a continuous function
`a` gives at every `s` an angle of this vector, in units of a full turn, and
`a (s + 2π) = a s + w` for an integer `w`, then `w = -1`. -/
theorem eq_neg_one_of_angle_cos_neg_sin {a : ℝ → ℝ} {w : ℤ} (ha : Continuous a)
    (hw : ∀ s, a (s + 2 * π) = a s + w)
    (h : ∀ s, Real.cos s * Real.sin (2 * π * a s) = -Real.sin s * Real.cos (2 * π * a s) ∧
      0 < Real.cos s * Real.cos (2 * π * a s) + -Real.sin s * Real.sin (2 * π * a s)) :
    w = -1 := by
  have hπ : 0 < π := Real.pi_pos
  have hint : ∀ s, ∃ n : ℤ, a s + s / (2 * π) = n := by
    intro s
    obtain ⟨h1, h2⟩ := h s
    have hsin : Real.sin (2 * π * a s + s) = 0 := by
      rw [Real.sin_add]
      linear_combination h1
    have hcos : 0 < Real.cos (2 * π * a s + s) := by
      rw [Real.cos_add]
      linarith
    have hone : Real.cos (2 * π * a s + s) = 1 := by
      have hsq := Real.sin_sq_add_cos_sq (2 * π * a s + s)
      rw [hsin] at hsq
      nlinarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hone
    refine ⟨n, ?_⟩
    field_simp
    linarith
  have hb : Continuous fun s : ℝ => a s + s / (2 * π) := by fun_prop
  have e := eq_of_continuous_of_forall_exists_intCast hb hint (0 + 2 * π) 0
  simp only [hw 0] at e
  have e2 : (0 + 2 * π) / (2 * π) = 1 := by
    field_simp
    ring
  rw [e2, zero_div] at e
  have : (w : ℝ) = -1 := by linarith
  exact_mod_cast this

end Kuperberg
