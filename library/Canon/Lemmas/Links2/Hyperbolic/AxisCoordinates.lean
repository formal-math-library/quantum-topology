/-
Coordinates of hyperbolic 3-space that are adapted to the isometries along the vertical geodesic.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Hyperbolic.AffineMatrix

/-!
# Coordinates along a geodesic

* `Published2.AxisQuotient.hemispherePoint w`: the point `(z, t)` of the unit hemisphere with
  `z / t = w`.
* `Published2.AxisQuotient.axisCoordinates u`: the coordinates `(s, w)` of the point to which the
  isometry with complex length `s u` takes `hemispherePoint w`.
-/

open Complex Hyperbolic Hyperbolic.UpperHalfSpace Topology

noncomputable section

namespace Published2.AxisQuotient

/-- The complex lengths of isometries along the same geodesic add up. -/
theorem axial_axial (u v : ℂ) (p : UpperHalfSpace) : axial u (axial v p) = axial (u + v) p :=
  UpperHalfSpace.ext (by simp [axial, exp_add, mul_assoc])
    (by simp [axial, Real.exp_add, mul_assoc])

/-- The isometry with complex length zero. -/
theorem axial_zero (p : UpperHalfSpace) : axial 0 p = p :=
  UpperHalfSpace.ext (by simp [axial]) (by simp [axial])

/-- The map `axial u` is an isometry. -/
theorem exists_isometryEquiv_axial (u : ℂ) :
    ∃ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, γ p = axial u p :=
  ⟨moebius (affineMatrix u 0), fun p => UpperHalfSpace.ext
    ((affineMatrix_smul_z u 0 p).trans (add_zero _)) (affineMatrix_smul_t u 0 p)⟩

/-- A map to hyperbolic space is continuous if its two coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → UpperHalfSpace} :
    Continuous f ↔ Continuous (fun x => (f x).z) ∧ Continuous fun x => (f x).t :=
  isOpenEmbedding_coords.isEmbedding.continuous_iff.trans continuous_prodMk

/-- The Euclidean distance of a point from the origin. -/
def radius (p : UpperHalfSpace) : ℝ := √(‖p.z‖ ^ 2 + p.t ^ 2)

/-- The distance from the origin is positive. -/
theorem radius_pos (p : UpperHalfSpace) : 0 < radius p := by
  have := p.t_pos
  exact Real.sqrt_pos.2 (by positivity)

/-- An isometry along the vertical geodesic multiplies the distance from the origin. -/
theorem radius_axial (u : ℂ) (p : UpperHalfSpace) :
    radius (axial u p) = Real.exp u.re * radius p := by
  rw [radius, radius, ← Real.sqrt_sq (Real.exp_pos u.re).le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp [axial, norm_exp]
  ring

/-- The point `(z, t)` of the unit hemisphere with `z / t = w`. -/
def hemispherePoint (w : ℂ) : UpperHalfSpace :=
  UpperHalfSpace.mk (w / √(1 + ‖w‖ ^ 2)) (1 / √(1 + ‖w‖ ^ 2)) (by positivity)

/-- The point lies on the unit hemisphere. -/
theorem radius_hemispherePoint (w : ℂ) : radius (hemispherePoint w) = 1 := by
  have h : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [radius, Real.sqrt_eq_one]
  simp [hemispherePoint, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- A point of the unit hemisphere is determined by `z / t`. -/
theorem hemispherePoint_of_radius {p : UpperHalfSpace} (hp : radius p = 1) :
    hemispherePoint (p.z / p.t) = p := by
  have ht := p.t_pos
  have h : √(1 + ‖p.z / p.t‖ ^ 2) = 1 / p.t := by
    have h1 := Real.sqrt_eq_one.1 hp
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), norm_div, norm_real,
      Real.norm_of_nonneg ht.le]
    field_simp
    linarith
  refine UpperHalfSpace.ext ?_ ?_
  · have : (p.t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [hemispherePoint, mk_z, h]
    push_cast
    field_simp
  · simp only [hemispherePoint, mk_t, h, one_div_one_div]

/-- The coordinates `(s, w)` of the point to which the isometry with complex length `s u` along the
vertical geodesic takes the point `hemispherePoint w` of the unit hemisphere. -/
def axisCoordinates (u : ℂ) (hu : u.re ≠ 0) : UpperHalfSpace ≃ₜ ℝ × ℂ where
  toFun p :=
    let s := Real.log (radius p) / u.re
    let q := axial (-(s * u)) p
    (s, q.z / q.t)
  invFun q := axial (q.1 * u) (hemispherePoint q.2)
  left_inv p := by
    have h : radius (axial (-((Real.log (radius p) / u.re : ℝ) * u)) p) = 1 := by
      rw [radius_axial, neg_re, re_ofReal_mul, div_mul_cancel₀ _ hu, Real.exp_neg,
        Real.exp_log (radius_pos p), inv_mul_cancel₀ (radius_pos p).ne']
    simp only
    rw [hemispherePoint_of_radius h, axial_axial, add_neg_cancel, axial_zero]
  right_inv q := by
    have h : Real.log (radius (axial (q.1 * u) (hemispherePoint q.2))) / u.re = q.1 := by
      rw [radius_axial, radius_hemispherePoint, mul_one, Real.log_exp, re_ofReal_mul,
        mul_div_cancel_right₀ _ hu]
    simp only [h]
    rw [axial_axial, neg_add_cancel, axial_zero]
    refine Prod.ext rfl ?_
    have : (√(1 + ‖q.2‖ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < √(1 + ‖q.2‖ ^ 2) by positivity).ne'
    simp [hemispherePoint]
    field_simp
  continuous_toFun := by
    obtain ⟨hz, ht⟩ := continuous_iff.1 continuous_id
    have hr : Continuous radius := by
      unfold radius
      fun_prop
    have hs : Continuous fun p => Real.log (radius p) / u.re :=
      (hr.log fun p => (radius_pos p).ne').div_const _
    refine hs.prodMk ?_
    simp only [axial, mk_z, mk_t]
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    exact_mod_cast (mul_pos (Real.exp_pos _) p.t_pos).ne'
  continuous_invFun := by
    refine continuous_iff.2 ⟨?_, ?_⟩
    · simp only [axial, hemispherePoint, mk_z]
      refine .mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_)
      exact_mod_cast (show 0 < √(1 + ‖q.2‖ ^ 2) by positivity).ne'
    · simp only [axial, hemispherePoint, mk_t]
      refine .mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_)
      exact (show 0 < √(1 + ‖q.2‖ ^ 2) by positivity).ne'

/-- The inverse of the coordinates. -/
theorem axisCoordinates_symm_apply (u : ℂ) (hu : u.re ≠ 0) (q : ℝ × ℂ) :
    (axisCoordinates u hu).symm q = axial (q.1 * u) (hemispherePoint q.2) := rfl

/-- The isometry with complex length `r u` adds `r` to the first coordinate. -/
theorem axisCoordinates_axial (u : ℂ) (hu : u.re ≠ 0) (r : ℝ) (p : UpperHalfSpace) :
    axisCoordinates u hu (axial (r * u) p) =
      ((axisCoordinates u hu p).1 + r, (axisCoordinates u hu p).2) := by
  rw [← Homeomorph.eq_symm_apply, axisCoordinates_symm_apply]
  conv_lhs => rw [← (axisCoordinates u hu).symm_apply_apply p, axisCoordinates_symm_apply,
    axial_axial]
  simp only [ofReal_add, add_mul, add_comm]

end Published2.AxisQuotient
