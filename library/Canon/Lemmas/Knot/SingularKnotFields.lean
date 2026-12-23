/-
Maps of the circle read along `t ↦ exp (i t)`: the conditions of `Knot.HasOnlyDoublePoints` on
the curve `t ↦ f (exp (i t))`, vertical vectors along plane curves, and a circle with a kink.
-/
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Lemmas.Knot.SingularKnotExamples
import Canon.Lemmas.Knot.SingularFramedCurves
import Canon.Lemmas.Knot.CircleFields
import Canon.Lemmas.Manifold.CircleCompExp
import Canon.Lemmas.Manifold.KinkedPlane

/-!
# Maps of the circle read along the exponential parametrisation

A closed curve in `ℝ³` is often given as a map `f` of the unit circle together with conditions on
the periodic curve `t ↦ f (exp (i t))`.  This file passes between such conditions and
`Knot.HasOnlyDoublePoints f`, and it provides curves and fields for tests.

## Main definitions and results

* `Knot.hasOnlyDoublePoints_of_comp_circleExp`: a map `f` of the circle has only double points
  if `t ↦ f (exp (i t))` is smooth with nowhere vanishing derivative and every point with two
  preimages is a double point of `f`.
* `Knot.contDiff_comp_circleExp`, `Knot.HasOnlyDoublePoints.deriv_comp_circleExp_ne_zero`: the
  converse statements.
* `Knot.isDoublePoint_circleDescent_lemniscateCurve_iff`: the origin is the only double point of
  the figure-eight.
* `Knot.inner_vertical_deriv_circleDescent`: a vertical vector is perpendicular to the velocity
  of a plane curve.
* `Knot.CircleField.sway`: the vertical field `(0, 0, x)`, with two simple zeros.
* `Knot.exists_mem_Ico_circleExp_eq`, `Knot.injOn_circleExp_Ico`: the parameters in `[0, 2π)`
  correspond to the points of the circle.
* `Knot.kinkMap`: the map `(x, y) ↦ (x, y, y |y|)` of the circle, which is injective and
  differentiable along `t ↦ exp (i t)` with nowhere vanishing derivative, but not smooth.
-/

open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Knot

/-! ### The conditions on the curve `t ↦ f (exp (i t))` -/

section Fields

variable {f : Circle → EuclideanSpace ℝ (Fin 3)}

/-- For a smooth map `f` of the circle the curve `t ↦ f (exp (i t))` is smooth. -/
theorem contDiff_comp_circleExp
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    ContDiff ℝ ∞ fun t => f (Circle.exp t) :=
  contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)

/-- A map `f` of the circle has only double points if the curve `t ↦ f (exp (i t))` is smooth,
its derivative vanishes nowhere, and the common image of two different points of the circle is
always a double point of `f`. -/
theorem hasOnlyDoublePoints_of_comp_circleExp (h1 : ContDiff ℝ ∞ fun t => f (Circle.exp t))
    (h2 : ∀ t, deriv (fun t => f (Circle.exp t)) t ≠ 0)
    (h3 : ∀ z w, z ≠ w → f z = f w → Manifold.IsDoublePoint (𝓡 1) f (f z)) :
    HasOnlyDoublePoints f := by
  refine ⟨(Manifold.forall_mfderiv_circle_ne_zero_iff
    (Manifold.mdifferentiable_circle_of_contDiff_comp_exp h1)).2 h2, ?_⟩
  rintro p ⟨z, w, hzw, rfl, hw⟩
  exact h3 z w hzw hw.symm

/-- If a differentiable map `f` of the circle has only double points, then the derivative of
the curve `t ↦ f (exp (i t))` vanishes nowhere. -/
theorem HasOnlyDoublePoints.deriv_comp_circleExp_ne_zero
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f) (h : HasOnlyDoublePoints f)
    (t : ℝ) : deriv (fun t => f (Circle.exp t)) t ≠ 0 :=
  (Manifold.forall_mfderiv_circle_ne_zero_iff hf).1 h.1 t

end Fields

/-- The map of the circle given by a periodic curve `γ`, read along `t ↦ exp (i t)`, is
`γ`. -/
theorem circleDescent_circleExp {X : Type*} {γ : ℝ → X}
    (hper : Function.Periodic γ (2 * Real.pi)) :
    (fun t : ℝ => Manifold.circleDescent γ (Circle.exp t)) = γ :=
  funext (Manifold.circleDescent_exp hper)

/-- A map `f` of the circle that is the curve `γ` along `t ↦ exp (i t)` is the map of the circle
given by `γ`. -/
theorem eq_circleDescent_of_circleExp {X : Type*} {f : Circle → X} {γ : ℝ → X}
    (h : ∀ t, f (Circle.exp t) = γ t) : f = Manifold.circleDescent γ :=
  (Manifold.circleDescent_comp_exp f).symm.trans (congrArg Manifold.circleDescent (funext h))

/-! ### The figure-eight and the plane circle -/

/-- The figure-eight, as a map of the circle, sends the point `1` to the origin. -/
theorem circleDescent_lemniscateCurve_one : Manifold.circleDescent lemniscateCurve 1 = 0 := by
  rw [← Circle.exp_zero, Manifold.circleDescent_exp periodic_lemniscateCurve]
  exact lemniscateCurve_zero

/-- The only double point of the figure-eight, as a map of the circle, is the origin. -/
theorem isDoublePoint_circleDescent_lemniscateCurve_iff (p : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsDoublePoint (𝓡 1) (Manifold.circleDescent lemniscateCurve) p ↔ p = 0 := by
  have h := lemniscateKnot.isDoublePoint_circleDescent_iff p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := h.1 hp
    rw [← hj]
    exact lemniscateCurve_zero
  · rintro rfl
    exact h.2 ⟨0, lemniscateCurve_zero⟩

/-- The plane circle, as a map of the unit circle, is injective. -/
theorem CircleField.planeCircle_injective : Function.Injective CircleField.planeCircle := by
  intro z w h
  have h0 : (z : ℂ).re = (w : ℂ).re := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (z : ℂ).im = (w : ℂ).im := congrFun (congrArg WithLp.ofLp h) 1
  exact Circle.ext (Complex.ext h0 h1)

/-! ### Vertical vectors along plane curves -/

/-- A vertical vector is perpendicular to the velocity of a plane curve, read as a map of the
circle along `t ↦ exp (i t)`. -/
theorem inner_vertical_deriv_circleDescent {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (hper : Function.Periodic γ (2 * Real.pi)) (h2 : ∀ t, γ t 2 = 0)
    (a t : ℝ) :
    ⟪(!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)),
      deriv (fun t => Manifold.circleDescent γ (Circle.exp t)) t⟫_ℝ = 0 := by
  rw [circleDescent_circleExp hper]
  have h := deriv_apply_two_of_planar hγ h2 t
  simp [PiLp.inner_apply, Fin.sum_univ_three, h]

/-! ### The vertical field with two simple zeros above the points `(0, ±1)` -/

namespace CircleField

/-- A point of the circle group with vanishing real part is `exp (i π / 2)` or
`exp (-i π / 2)`. -/
theorem eq_exp_of_re_eq_zero {z : Circle} (h : (z : ℂ).re = 0) :
    z = Circle.exp (Real.pi / 2) ∨ z = Circle.exp (-(Real.pi / 2)) := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [h, mul_zero, zero_add] at hn
  rcases mul_self_eq_one_iff.mp hn with h1 | h1
  · exact Or.inl (Circle.ext (Complex.ext (by rw [h, re_exp, Real.cos_pi_div_two])
      (by rw [h1, im_exp, Real.sin_pi_div_two])))
  · exact Or.inr (Circle.ext (Complex.ext (by rw [h, re_exp, Real.cos_neg, Real.cos_pi_div_two])
      (by rw [h1, im_exp, Real.sin_neg, Real.sin_pi_div_two])))

/-- The vertical field `(0, 0, x)` along a curve given as a map of the circle. -/
def sway (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (z : ℂ).re]

/-- Along `t ↦ exp (i t)` the field `sway` is `t ↦ (0, 0, cos t)`. -/
theorem sway_exp : (fun t : ℝ => sway (Circle.exp t)) = fun t => !₂[0, 0, Real.cos t] := by
  funext t
  rw [sway, re_exp]

/-- The field `sway` is smooth. -/
theorem contDiff_sway : ContDiff ℝ ∞ fun t : ℝ => sway (Circle.exp t) := by
  rw [sway_exp, contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_cos

/-- The derivative of the field `sway` at `exp (i t)` is `(0, 0, -sin t)`. -/
theorem deriv_sway (t : ℝ) :
    deriv (fun s : ℝ => sway (Circle.exp s)) t = !₂[0, 0, -Real.sin t] := by
  rw [sway_exp]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_cos t

/-- The field `sway` vanishes exactly at the points of the circle with vanishing real part. -/
theorem sway_eq_zero_iff (z : Circle) : sway z = 0 ↔ (z : ℂ).re = 0 := by
  rw [sway, vertical_eq_zero_iff]

/-- The zeros of the field `sway` are the points `exp (i π / 2)` and `exp (-i π / 2)`. -/
theorem setOf_sway_eq_zero :
    {z : Circle | sway z = 0} = {Circle.exp (Real.pi / 2), Circle.exp (-(Real.pi / 2))} := by
  ext z
  constructor
  · intro hz
    exact eq_exp_of_re_eq_zero ((sway_eq_zero_iff z).1 hz)
  · rintro (rfl | rfl)
    · exact (sway_eq_zero_iff _).2 (by rw [re_exp, Real.cos_pi_div_two])
    · exact (sway_eq_zero_iff _).2 (by rw [re_exp, Real.cos_neg, Real.cos_pi_div_two])

/-- The zeros of the field `sway` are simple. -/
theorem deriv_sway_ne_zero (t : ℝ) (h : sway (Circle.exp t) = 0) :
    deriv (fun s : ℝ => sway (Circle.exp s)) t ≠ 0 := by
  rw [deriv_sway, Ne, vertical_eq_zero_iff]
  rw [sway_eq_zero_iff, re_exp] at h
  intro hs
  have := Real.sin_sq_add_cos_sq t
  rw [h, neg_eq_zero.1 hs] at this
  norm_num at this

end CircleField

/-! ### Parameters in one period -/

/-- Every point of the circle is `exp (i t)` for a parameter `t` in `[0, 2π)`. -/
theorem exists_mem_Ico_circleExp_eq (z : Circle) :
    ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Circle.exp t = z := by
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z
  refine ⟨toIcoMod Real.two_pi_pos 0 t₀, ?_, ?_⟩
  · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t₀
    rwa [zero_add] at h
  · rw [Manifold.circleExp_eq_iff_sub]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 t₀, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring

/-- Two parameters in `[0, 2π)` with the same point `exp (i t)` of the circle are equal. -/
theorem injOn_circleExp_Ico : Set.InjOn Circle.exp (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht h
  obtain ⟨m, hm⟩ := (Manifold.circleExp_eq_iff_sub s t).1 h
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : (-1 : ℝ) < m := by
    by_contra hc
    push Not at hc
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  have h3 : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [h3] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  linarith

/-! ### A circle with a kink -/

/-- The function `y ↦ y |y|` is differentiable, with derivative `2 |y|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (hasDerivAt_id x).mul (hasDerivAt_abs_neg hx)
    have e : (2 * |x| : ℝ) = 1 * |x| + id x * -1 := by
      rw [abs_of_neg hx]; simp only [id]; ring
    rw [e]
    exact h
  · have h1 : (fun y : ℝ => |y|) =o[nhds 0] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have h2 := (Asymptotics.isBigO_refl (fun y : ℝ => y) (nhds 0)).mul_isLittleO h1
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa using h2
  · have h := (hasDerivAt_id x).mul (hasDerivAt_abs_pos hx)
    have e : (2 * |x| : ℝ) = 1 * |x| + id x * 1 := by
      rw [abs_of_pos hx]; simp only [id]; ring
    rw [e]
    exact h

/-- The map `(x, y) ↦ (x, y, y |y|)` of the unit circle to `ℝ³`: a closed curve over the plane
circle with a kink in its height. -/
def kinkMap (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, (z : ℂ).im * |(z : ℂ).im|]

/-- The map `kinkMap` is injective. -/
theorem kinkMap_injective : Function.Injective kinkMap := by
  intro z w h
  have h0 : (z : ℂ).re = (w : ℂ).re := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (z : ℂ).im = (w : ℂ).im := congrFun (congrArg WithLp.ofLp h) 1
  exact Circle.ext (Complex.ext h0 h1)

/-- Along `t ↦ exp (i t)` the map `kinkMap` is the curve `t ↦ (cos t, sin t, sin t |sin t|)`. -/
theorem kinkMap_exp : (fun t : ℝ => kinkMap (Circle.exp t)) =
    fun t => !₂[Real.cos t, Real.sin t, Real.sin t * |Real.sin t|] := by
  funext t
  simp only [kinkMap, CircleField.re_exp, CircleField.im_exp]

/-- The height `t ↦ sin t |sin t|` of the curve `kinkMap` has derivative `2 |sin t| cos t`. -/
theorem hasDerivAt_sin_mul_abs_sin (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t * |Real.sin t|) (2 * |Real.sin t| * Real.cos t) t :=
  (hasDerivAt_mul_abs (Real.sin t)).comp t (Real.hasDerivAt_sin t)

/-- The velocity of the curve `t ↦ kinkMap (exp (i t))` is `(-sin t, cos t, 2 |sin t| cos t)`. -/
theorem hasDerivAt_kinkMap (t : ℝ) : HasDerivAt (fun t : ℝ => kinkMap (Circle.exp t))
    (!₂[-Real.sin t, Real.cos t, 2 * |Real.sin t| * Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [kinkMap_exp, hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_sin_mul_abs_sin t

/-- The velocity of the curve `t ↦ kinkMap (exp (i t))` vanishes nowhere. -/
theorem deriv_kinkMap_ne_zero (t : ℝ) : deriv (fun t : ℝ => kinkMap (Circle.exp t)) t ≠ 0 := by
  rw [(hasDerivAt_kinkMap t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The curve `t ↦ kinkMap (exp (i t))` is not smooth: the derivative `2 |sin t| cos t` of its
height has a corner at `t = 0`. -/
theorem not_contDiff_kinkMap : ¬ ContDiff ℝ ∞ fun t : ℝ => kinkMap (Circle.exp t) := by
  intro h
  rw [kinkMap_exp] at h
  have hg : ContDiff ℝ ∞ fun t : ℝ => Real.sin t * |Real.sin t| := (contDiff_euclidean.1 h) 2
  have hd : deriv (fun t : ℝ => Real.sin t * |Real.sin t|) =
      fun t => 2 * |Real.sin t| * Real.cos t :=
    funext fun t => (hasDerivAt_sin_mul_abs_sin t).deriv
  have hd' : DifferentiableAt ℝ (fun t : ℝ => 2 * |Real.sin t| * Real.cos t) 0 := by
    rw [← hd]
    exact ((contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)) 0
  refine KinkedPlane.not_differentiableAt_abs_sin ?_
  have e : (fun s : ℝ => |Real.sin s|) = fun s =>
      2 * |Real.sin s| * Real.cos s * Real.cos s / 2 +
        Real.sin s * (Real.sin s * |Real.sin s|) := by
    funext s
    have h1 := Real.sin_sq_add_cos_sq s
    calc |Real.sin s| = |Real.sin s| * (Real.sin s ^ 2 + Real.cos s ^ 2) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [e]
  exact ((hd'.mul Real.differentiableAt_cos).div_const 2).add
    (Real.differentiableAt_sin.mul (hg.differentiable (by simp) 0))

/-- The map `kinkMap` is not a smooth map of the circle. -/
theorem not_contMDiff_kinkMap :
    ¬ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ kinkMap := fun h =>
  not_contDiff_kinkMap (contDiff_comp_circleExp h)

end Knot
