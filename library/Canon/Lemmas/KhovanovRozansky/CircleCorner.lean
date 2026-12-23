import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# A round circle and a curve with a corner in three-space

Two curves in `(ℝ × ℝ) × ℝ` for the tests of tangles in the unit ball.

* The circle of radius `1 / 2` about the origin in the plane of the first two coordinates, as a
  map `circlePoint` on `AddCircle 1` and as the periodic path `circlePath`: the map is continuous
  and injective, its image is the circle, and the path is continuously differentiable with a
  velocity that does not vanish.
* The union of the segments from `(-1, 0, 0)` to `(0, 1 / 2, 0)` and from there to `(1, 0, 0)`:
  a continuously differentiable curve that stays on it has velocity zero whenever it passes
  through the corner (`deriv_eq_zero_of_corner`).
-/

open Set

namespace KhovanovRozansky.CircleCorner

/-! ### The circle of radius `1 / 2` -/

/-- The point at the time `u` of the circle of radius `1 / 2` about the origin in the plane of
the first two coordinates, run through once in unit time. -/
noncomputable def circlePath (u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((Real.cos (2 * Real.pi * u) / 2, Real.sin (2 * Real.pi * u) / 2), 0)

/-- The point of the angle `θ` of the circle of radius `1 / 2` about the origin in the plane of
the first two coordinates. -/
noncomputable def circlePoint (θ : AddCircle (1 : ℝ)) : (ℝ × ℝ) × ℝ :=
  (((θ.toCircle : ℂ).re / 2, (θ.toCircle : ℂ).im / 2), 0)

/-- The point of the angle of a real number `u` is the point of the path at the time `u`. -/
theorem circlePoint_coe (u : ℝ) : circlePoint (u : AddCircle (1 : ℝ)) = circlePath u := by
  have h : (2 * Real.pi / 1 * u : ℝ) = 2 * Real.pi * u := by ring
  simp only [circlePoint, circlePath, AddCircle.toCircle_apply_mk, Circle.coe_exp, h,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The points of the circle are at the distance `1 / 2` from the third axis. -/
theorem circlePoint_sq (θ : AddCircle (1 : ℝ)) :
    (circlePoint θ).1.1 ^ 2 + (circlePoint θ).1.2 ^ 2 = 1 / 4 := by
  have h := Circle.normSq_coe θ.toCircle
  rw [Complex.normSq_apply] at h
  show ((θ.toCircle : ℂ).re / 2) ^ 2 + ((θ.toCircle : ℂ).im / 2) ^ 2 = 1 / 4
  nlinarith

/-- Different angles give different points of the circle. -/
theorem circlePoint_injective : Function.Injective circlePoint := by
  intro θ θ' h
  have h1 : (θ.toCircle : ℂ).re / 2 = (θ'.toCircle : ℂ).re / 2 :=
    congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
  have h2 : (θ.toCircle : ℂ).im / 2 = (θ'.toCircle : ℂ).im / 2 :=
    congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) h
  exact AddCircle.injective_toCircle one_ne_zero
    (Circle.ext (Complex.ext (by linarith) (by linarith)))

/-- The point of the circle depends continuously on the angle. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  have h : Continuous fun θ : AddCircle (1 : ℝ) => (θ.toCircle : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact (((Complex.continuous_re.comp h).div_const 2).prodMk
    ((Complex.continuous_im.comp h).div_const 2)).prodMk continuous_const

/-- Every point at the distance `1 / 2` from the third axis in the plane of the first two
coordinates is a point of the circle. -/
theorem exists_circlePoint_eq {v : (ℝ × ℝ) × ℝ} (h1 : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 4)
    (h2 : v.2 = 0) : ∃ θ, circlePoint θ = v := by
  have hz : ‖(⟨2 * v.1.1, 2 * v.1.2⟩ : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    linarith
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective
    ⟨_, mem_sphere_zero_iff_norm.2 hz⟩
  rw [AddCircle.homeomorphCircle_apply] at hθ
  refine ⟨θ, ?_⟩
  unfold circlePoint
  rw [hθ]
  refine Prod.ext (Prod.ext ?_ ?_) h2.symm
  · show 2 * v.1.1 / 2 = v.1.1
    ring
  · show 2 * v.1.2 / 2 = v.1.2
    ring

/-- The velocity of the path around the circle. -/
theorem hasDerivAt_circlePath (u : ℝ) :
    HasDerivAt circlePath ((-(Real.pi * Real.sin (2 * Real.pi * u)),
      Real.pi * Real.cos (2 * Real.pi * u)), 0) u := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hc := ((Real.hasDerivAt_cos _).comp u h).div_const 2
  have hs := ((Real.hasDerivAt_sin _).comp u h).div_const 2
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
  exact ((hc.prodMk hs).prodMk h0).congr_deriv (Prod.ext (Prod.ext (by ring) (by ring)) rfl)

/-- The velocity of the path around the circle does not vanish. -/
theorem deriv_circlePath_ne (u : ℝ) : deriv circlePath u ≠ 0 := by
  rw [(hasDerivAt_circlePath u).deriv]
  intro h
  have h1 : -(Real.pi * Real.sin (2 * Real.pi * u)) = 0 :=
    congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
  have h2 : Real.pi * Real.cos (2 * Real.pi * u) = 0 :=
    congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) h
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have h4 : Real.sin (2 * Real.pi * u) = 0 :=
    (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left Real.pi_pos.ne'
  have h5 : Real.cos (2 * Real.pi * u) = 0 := (mul_eq_zero.1 h2).resolve_left Real.pi_pos.ne'
  rw [h4, h5] at h3
  norm_num at h3

/-- The path around the circle is continuously differentiable. -/
theorem contDiff_circlePath : ContDiff ℝ 1 circlePath := by
  unfold circlePath
  fun_prop

/-! ### Two segments that meet in a corner -/

/-- The points of the two segments from `(-1, 0, 0)` to `(0, 1 / 2, 0)` and from there to
`(1, 0, 0)` lie, in the plane of the first two coordinates, under the two lines through the
corner `(0, 1 / 2, 0)` that carry the segments. -/
theorem le_of_mem_corner {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ segment ℝ (((-1, 0), 0) : (ℝ × ℝ) × ℝ) ((0, 1 / 2), 0) ∪
      segment ℝ (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ((1, 0), 0)) :
    v.1.2 + v.1.1 / 2 ≤ 1 / 2 ∧ v.1.2 - v.1.1 / 2 ≤ 1 / 2 ∧ v.2 = 0 := by
  rcases hv with ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, zero_add]
    exact ⟨by linarith, by linarith, trivial⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, zero_add]
    exact ⟨by linarith, by linarith, trivial⟩

/-- A continuously differentiable curve that stays on the two segments near a time at which it
passes through the corner `(0, 1 / 2, 0)` has velocity zero at that time: on the curve, each of
the two linear functions that are constant on one of the segments has a local maximum there, and
so has the third coordinate. -/
theorem deriv_eq_zero_of_corner {γ : ℝ → (ℝ × ℝ) × ℝ} (hγ : ContDiff ℝ 1 γ) {u : ℝ}
    (hV : ∀ᶠ u' in nhds u, γ u' ∈ segment ℝ (((-1, 0), 0) : (ℝ × ℝ) × ℝ) ((0, 1 / 2), 0) ∪
      segment ℝ (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ((1, 0), 0))
    (hu : γ u = ((0, 1 / 2), 0)) : deriv γ u = 0 := by
  have hd : HasDerivAt γ (deriv γ u) u := (hγ.differentiable one_ne_zero u).hasDerivAt
  have key : ∀ l : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ, (∀ᶠ u' in nhds u, l (γ u') ≤ l (γ u)) →
      l (deriv γ u) = 0 := fun l hl =>
    IsLocalMax.hasDerivAt_eq_zero hl (l.hasFDerivAt.comp_hasDerivAt u hd)
  have h1 := key ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (hV.mono fun u' h => by
      have h' := (le_of_mem_corner h).1
      rw [hu]
      show (γ u').1.2 + 1 / 2 * (γ u').1.1 ≤ 1 / 2 + 1 / 2 * 0
      linarith)
  have h2 := key ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (hV.mono fun u' h => by
      have h' := (le_of_mem_corner h).2.1
      rw [hu]
      show (γ u').1.2 - 1 / 2 * (γ u').1.1 ≤ 1 / 2 - 1 / 2 * 0
      linarith)
  have h3 := key (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (hV.mono fun u' h => by
    have h' := (le_of_mem_corner h).2.2
    rw [hu]
    show (γ u').2 ≤ 0
    exact h'.le)
  have h1' : (deriv γ u).1.2 + 1 / 2 * (deriv γ u).1.1 = 0 := h1
  have h2' : (deriv γ u).1.2 - 1 / 2 * (deriv γ u).1.1 = 0 := h2
  have h3' : (deriv γ u).2 = 0 := h3
  exact Prod.ext (Prod.ext (by show (deriv γ u).1.1 = 0; linarith)
    (by show (deriv γ u).1.2 = 0; linarith)) h3'

end KhovanovRozansky.CircleCorner
