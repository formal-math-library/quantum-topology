/-
The stereographic projections of Euclidean three-space to the plane, as maps of the complement of
a ray which are constant along the rays from the origin.
-/
import Canon.Lemmas.Knot.LevelPlane
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Stereographic projections, extended along the rays

The stereographic projection of the unit sphere of `ℝ³` from the pole `(s, 0, 0)`, `s = ± 1`, to
the plane `x = 0`, identified with the complex line, is `y ↦ (y₁ + i y₂) / (1 - s y₀)`.  This
file studies the map `Knot.planeStereo s y = (y₁ + i y₂) / (‖y‖ - s y₀)` of `ℝ³`, which is the
stereographic projection composed with the central projection to the unit sphere, so that it is
constant along the rays from the origin, and its inverse `Knot.planeStereoInv s` on the sphere.
(The stereographic projection of the three-sphere to `ℝ³` is `Knot.stereoProj`.)

## Main results

* `Knot.planeStereo_smul`: the map is constant along the rays.
* `Knot.inversion_planeStereo`: the two projections differ by the inversion in the unit circle.
* `Knot.planeStereo_planeStereoInv`, `Knot.planeStereoInv_planeStereo`: the projection is a
  bijection of the unit sphere minus the pole onto the plane.
* `Knot.eq_zero_of_fderiv_planeStereo_eq_zero`: at a point of the unit sphere, the kernel of the
  derivative of the projection is the radial line.
-/

open scoped ContDiff Topology
open Set

namespace Knot

/-- The square of the norm of a point of `ℝ³` in terms of its first coordinate and its plane
coordinate. -/
theorem norm_sq_eq_add_norm_planeCoord_sq (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + ‖planeCoord y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [planeCoord]
  ring

/-- The plane coordinate of a multiple of a point. -/
theorem planeCoord_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    planeCoord (t • y) = t • planeCoord y := by
  apply Complex.ext <;> simp [planeCoord]

/-- The stereographic projection from the pole `(s, 0, 0)`, `s = ± 1`, of the unit sphere of
`ℝ³` to the plane `x = 0`, extended to `ℝ³` so as to be constant along the rays from the origin:
the point `y` goes to `(y₁ + i y₂) / (‖y‖ - s y₀)`. -/
noncomputable def planeStereo (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((‖y‖ - s * y 0)⁻¹ : ℝ) • planeCoord y

/-- The inverse of the stereographic projection from the pole `(s, 0, 0)`: the point `u` of the
plane goes to the point `(s (|u|² - 1), 2 u) / (|u|² + 1)` of the unit sphere. -/
noncomputable def planeStereoInv (s : ℝ) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ((‖u‖ ^ 2 + 1)⁻¹ : ℝ) • levelPoint (s * (‖u‖ ^ 2 - 1)) (2 * u)

variable {s : ℝ}

/-- The denominator of the stereographic projection is positive off the ray through the pole. -/
theorem planeStereo_denom_pos (hs : s ^ 2 = 1) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ¬(planeCoord y = 0 ∧ 0 ≤ s * y 0)) : 0 < ‖y‖ - s * y 0 := by
  have h1 := norm_sq_eq_add_norm_planeCoord_sq y
  have h2 : (s * y 0) ^ 2 = y 0 ^ 2 := by rw [mul_pow, hs, one_mul]
  have h3 := norm_nonneg y
  by_cases hp : planeCoord y = 0
  · have h4 : s * y 0 < 0 := by
      by_contra h
      exact hy ⟨hp, not_lt.1 h⟩
    linarith
  · have h4 : 0 < ‖planeCoord y‖ := norm_pos_iff.2 hp
    by_contra h
    rw [not_lt] at h
    nlinarith

/-- The product of the denominators of the two stereographic projections. -/
theorem planeStereo_denom_mul (hs : s ^ 2 = 1) (y : EuclideanSpace ℝ (Fin 3)) :
    (‖y‖ - s * y 0) * (‖y‖ + s * y 0) = ‖planeCoord y‖ ^ 2 := by
  have h1 := norm_sq_eq_add_norm_planeCoord_sq y
  have h2 : (s * y 0) ^ 2 = y 0 ^ 2 := by rw [mul_pow, hs, one_mul]
  nlinarith

/-- The stereographic projection is constant along the rays from the origin. -/
theorem planeStereo_smul {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 3)) :
    planeStereo s (t • y) = planeStereo s y := by
  have h1 : ‖t • y‖ - s * (t • y) 0 = t * (‖y‖ - s * y 0) := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    simp
    ring
  rw [planeStereo, planeStereo, h1, planeCoord_smul, smul_smul, mul_inv, mul_assoc, mul_comm _ t,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- The stereographic projection is smooth off the origin and the ray through the pole. -/
theorem contDiffAt_planeStereo {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0)
    (hd : ‖y‖ - s * y 0 ≠ 0) : ContDiffAt ℝ ∞ (planeStereo s) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ - s * y 0) y :=
    (contDiffAt_norm ℝ hy).sub (contDiffAt_const.mul (by fun_prop))
  exact (h1.inv hd).smul contDiff_planeCoord.contDiffAt

/-- The two stereographic projections differ by the inversion in the unit circle. -/
theorem inversion_planeStereo (hs : s ^ 2 = 1) {y : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖y‖ - s * y 0 ≠ 0) (h2 : ‖y‖ + s * y 0 ≠ 0) :
    EuclideanGeometry.inversion (0 : ℂ) 1 (planeStereo s y) = planeStereo (-s) y := by
  have h3 := planeStereo_denom_mul hs y
  rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  have h4 : ‖y‖ - -s * y 0 = ‖y‖ + s * y 0 := by ring
  rw [planeStereo, planeStereo, h4, smul_smul]
  by_cases hp : planeCoord y = 0
  · rw [hp, smul_zero, smul_zero]
  · have hp' : ‖planeCoord y‖ ≠ 0 := norm_ne_zero_iff.2 hp
    congr 1
    rw [norm_smul, Real.norm_eq_abs, one_div, mul_inv, mul_pow, abs_inv, inv_inv, sq_abs,
      inv_pow, ← h3]
    field_simp

/-- The norms of the two stereographic projections of a point are inverse to each other. -/
theorem norm_planeStereo_neg (hs : s ^ 2 = 1) {y : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖y‖ - s * y 0 ≠ 0) (h2 : ‖y‖ + s * y 0 ≠ 0) :
    ‖planeStereo (-s) y‖ = ‖planeStereo s y‖⁻¹ := by
  rw [← inversion_planeStereo hs h1 h2]
  have h := EuclideanGeometry.dist_inversion_center (0 : ℂ) (planeStereo s y) 1
  rwa [dist_zero_right, dist_zero_right, one_pow, one_div] at h

/-- A multiple of a point of a plane `x = c`. -/
theorem smul_levelPoint (t c : ℝ) (z : ℂ) : t • levelPoint c z = levelPoint (t * c) (t • z) := by
  ext i
  fin_cases i <;> simp [levelPoint]

/-- The square of the norm of a point of a plane `x = c`. -/
theorem norm_levelPoint_sq (c : ℝ) (z : ℂ) : ‖levelPoint c z‖ ^ 2 = c ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_sq_eq_add_norm_planeCoord_sq, planeCoord_levelPoint, levelPoint_apply_zero]

/-- The inverse stereographic projection takes its values in the unit sphere. -/
theorem norm_planeStereoInv (hs : s ^ 2 = 1) (u : ℂ) : ‖planeStereoInv s u‖ = 1 := by
  have hq : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have h1 : ‖levelPoint (s * (‖u‖ ^ 2 - 1)) (2 * u)‖ = ‖u‖ ^ 2 + 1 := by
    have h2 : ‖levelPoint (s * (‖u‖ ^ 2 - 1)) (2 * u)‖ ^ 2 = (‖u‖ ^ 2 + 1) ^ 2 := by
      rw [norm_levelPoint_sq, norm_mul, Complex.norm_ofNat, mul_pow, hs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hq.le).1 h2
  rw [planeStereoInv, norm_smul, h1, Real.norm_of_nonneg (inv_nonneg.2 hq.le),
    inv_mul_cancel₀ hq.ne']

/-- The first coordinate of the inverse stereographic projection. -/
theorem planeStereoInv_apply_zero (s : ℝ) (u : ℂ) :
    planeStereoInv s u 0 = (‖u‖ ^ 2 + 1)⁻¹ * (s * (‖u‖ ^ 2 - 1)) := by
  simp [planeStereoInv]

/-- The plane coordinate of the inverse stereographic projection. -/
theorem planeCoord_planeStereoInv (s : ℝ) (u : ℂ) :
    planeCoord (planeStereoInv s u) = ((‖u‖ ^ 2 + 1)⁻¹ : ℝ) • (2 * u) := by
  rw [planeStereoInv, planeCoord_smul, planeCoord_levelPoint]

/-- The denominator of the stereographic projection at a point of the image of its inverse. -/
theorem planeStereoInv_denom (hs : s ^ 2 = 1) (u : ℂ) :
    ‖planeStereoInv s u‖ - s * planeStereoInv s u 0 = 2 * (‖u‖ ^ 2 + 1)⁻¹ := by
  have hq : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [norm_planeStereoInv hs, planeStereoInv_apply_zero]
  field_simp
  linear_combination (1 - ‖u‖ ^ 2) * hs

/-- The stereographic projection is a left inverse of the inverse stereographic projection. -/
theorem planeStereo_planeStereoInv (hs : s ^ 2 = 1) (u : ℂ) :
    planeStereo s (planeStereoInv s u) = u := by
  have hq : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [planeStereo, planeStereoInv_denom hs, planeCoord_planeStereoInv, smul_smul, mul_inv,
    inv_inv, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one, Complex.real_smul]
  push_cast
  ring

/-- The inverse stereographic projection is a left inverse of the stereographic projection on
the unit sphere minus the pole. -/
theorem planeStereoInv_planeStereo (hs : s ^ 2 = 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hd : 1 - s * x 0 ≠ 0) : planeStereoInv s (planeStereo s x) = x := by
  have h1 := planeStereo_denom_mul hs x
  rw [hx] at h1
  have hq : ‖planeStereo s x‖ ^ 2 = (1 + s * x 0) / (1 - s * x 0) := by
    rw [planeStereo, hx, norm_smul, mul_pow, ← h1, Real.norm_eq_abs, sq_abs]
    field_simp
  have hq1 : ‖planeStereo s x‖ ^ 2 + 1 = 2 / (1 - s * x 0) := by
    rw [hq]
    field_simp
    ring
  have hq2 : s * (‖planeStereo s x‖ ^ 2 - 1) = 2 * x 0 / (1 - s * x 0) := by
    rw [hq]
    field_simp
    linear_combination (2 * x 0) * hs
  have h2 : 2 * x 0 / (1 - s * x 0) = 2 / (1 - s * x 0) * x 0 := by ring
  have h3 : (2 : ℂ) * (((1 - s * x 0)⁻¹ : ℝ) • planeCoord x) =
      (2 / (1 - s * x 0) : ℝ) • planeCoord x := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [planeStereoInv, hq1, hq2, planeStereo, hx, h2, h3, ← smul_levelPoint,
    levelPoint_planeCoord, inv_smul_smul₀ (div_ne_zero two_ne_zero hd)]

/-- A point of a plane `x = c` is the sum of a multiple of the first basis vector and a point
of the plane `x = 0`. -/
theorem levelPoint_eq_smul_add (c : ℝ) (z : ℂ) :
    levelPoint c z = c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + levelPoint 0 z := by
  ext i
  fin_cases i <;> simp [levelPoint]

/-- The inverse stereographic projection is smooth. -/
theorem contDiff_planeStereoInv (s : ℝ) : ContDiff ℝ ∞ (planeStereoInv s) := by
  have hq : ContDiff ℝ ∞ (fun u : ℂ => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  have h1 : ContDiff ℝ ∞ (fun u : ℂ => (‖u‖ ^ 2 + 1)⁻¹) :=
    (hq.add contDiff_const).inv fun u => by positivity
  have h2 : ContDiff ℝ ∞ (fun u : ℂ => levelPoint (s * (‖u‖ ^ 2 - 1)) (2 * u)) := by
    have h3 : (fun u : ℂ => levelPoint (s * (‖u‖ ^ 2 - 1)) (2 * u)) = fun u : ℂ =>
        (s * (‖u‖ ^ 2 - 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + levelPoint 0 (2 * u) :=
      funext fun u => levelPoint_eq_smul_add _ _
    rw [h3]
    exact ((contDiff_const.mul (hq.sub contDiff_const)).smul contDiff_const).add
      ((contDiff_levelPoint 0).comp (contDiff_const.mul contDiff_id))
  exact h1.smul h2

/-- The derivative of a map which is constant along the ray through a point vanishes in the
direction of the point. -/
theorem fderiv_apply_self_eq_zero_of_forall_smul {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : V → V'} {x : V}
    (hf : DifferentiableAt ℝ f x) (h : ∀ t : ℝ, 0 < t → f (t • x) = f x) :
    fderiv ℝ f x x = 0 := by
  have h2 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h3 : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact hf.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f x x) 1 := h3.comp_hasDerivAt 1 h2
  have h4 : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] fun _ => f x := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht using h t ht
  exact (h1.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const 1 (f x))

/-- **The kernel of the derivative of the stereographic projection is the radial line.**  At a
point `x` of the unit sphere other than the pole, a vector orthogonal to `x` on which the
derivative of the projection vanishes is zero.  The derivative is onto the plane, the projection
having a smooth right inverse, so its kernel is a line, and it contains `x`. -/
theorem eq_zero_of_fderiv_planeStereo_eq_zero (hs : s ^ 2 = 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hd : 1 - s * x 0 ≠ 0) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : fderiv ℝ (planeStereo s) x w = 0) (hxw : inner ℝ x w = 0) : w = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hd' : ‖x‖ - s * x 0 ≠ 0 := by rwa [hx]
  have hdiff : DifferentiableAt ℝ (planeStereo s) x :=
    (contDiffAt_planeStereo hx0 hd').differentiableAt (by simp)
  have hAx : fderiv ℝ (planeStereo s) x x = 0 :=
    fderiv_apply_self_eq_zero_of_forall_smul hdiff fun t ht => planeStereo_smul ht x
  have hsurj : Function.Surjective (fderiv ℝ (planeStereo s) x) := by
    have hinv : planeStereoInv s (planeStereo s x) = x := planeStereoInv_planeStereo hs hx hd
    have h1 : fderiv ℝ (planeStereo s ∘ planeStereoInv s) (planeStereo s x) =
        (fderiv ℝ (planeStereo s) x).comp (fderiv ℝ (planeStereoInv s) (planeStereo s x)) := by
      have h2 := fderiv_comp (planeStereo s x) (g := planeStereo s) (f := planeStereoInv s)
        (by rw [hinv]; exact hdiff) ((contDiff_planeStereoInv s).differentiable (by simp) _)
      rwa [hinv] at h2
    have h3 : planeStereo s ∘ planeStereoInv s = id := funext (planeStereo_planeStereoInv hs)
    rw [h3, fderiv_id] at h1
    intro u
    refine ⟨fderiv ℝ (planeStereoInv s) (planeStereo s x) u, ?_⟩
    have h4 := DFunLike.congr_fun h1 u
    simpa using h4.symm
  have hker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (planeStereo s) x).toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (planeStereo s) x).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨x, hAx⟩ : LinearMap.ker (fderiv ℝ (planeStereo s) x).toLinearMap)
    (fun h => hx0 (congrArg Subtype.val h))).1 hker ⟨w, hw⟩
  have hcw : c • x = w := congrArg Subtype.val hc
  rw [← hcw, inner_smul_right, real_inner_self_eq_norm_sq, hx] at hxw
  have hc0 : c = 0 := by simpa using hxw
  rw [← hcw, hc0, zero_smul]

end Knot
