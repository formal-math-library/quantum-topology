/-
The exterior of the great circle of the 3-sphere and its angle.
-/
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.SphereOpenBook

/-!
# The exterior of the great circle

The great circle `z₂ = 0` of the 3-sphere has a tube for every framing `k`.  On the exterior of such
a tube `z₂` is not zero, and its direction is a map to the circle.  The exterior contains the disc
of all points with `‖z₁‖ ≤ ‖z₂‖` and `z₂ > 0`.
-/

open Metric Knot Knot.OpenBook Knot.SphereTube

noncomputable section

namespace Published2.LinkExterior

/-- The moduli of the coordinates of a point of a tube. -/
theorem norm_z_tubeFun (k : ℤ) (t : ℝ) (w : ℂ) :
    ‖z₁ (tubeFun k (t, w))‖ = (rho (t, w))⁻¹ ∧ ‖z₂ (tubeFun k (t, w))‖ = (rho (t, w))⁻¹ * ‖w‖ := by
  have h := (inv_pos.2 (rho_pos (t, w))).le
  obtain ⟨h1, h2⟩ := Manifold3.SphereBook.z_tubeFun k (t, w)
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, norm_twist,
    Real.norm_of_nonneg h, mul_one]
  exact ⟨rfl, rfl⟩

/-- A point with `‖z₁‖ ≤ ‖z₂‖` lies in the exterior of each standard tube of the great circle. -/
theorem mem_exterior_tube (k : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖) :
    x ∈ (tube k).exterior := by
  intro hmem
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := Set.mem_iUnion.1 hmem
  have hρ := inv_pos.2 (rho_pos (t, w))
  obtain ⟨h1, h2⟩ := norm_z_tubeFun k t w
  have hx' : ‖z₁ (tubeFun k (t, w))‖ ≤ ‖z₂ (tubeFun k (t, w))‖ := hx
  rw [h1, h2] at hx'
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  nlinarith

/-- The second coordinate does not vanish on the exterior of a tube of the great circle. -/
theorem z₂_ne_zero {k : ℤ} (x : (tube k).exterior) :
    z₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 ((Manifold3.SphereBook.mem_greatCircle_iff _).2 h)
  exact x.2 (Set.mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, by simp⟩, ((tube k).core i t).trans ht⟩)

/-- The direction of the second coordinate, on the exterior of a tube of the great circle. -/
def angle (k : ℤ) (x : (tube k).exterior) : Circle :=
  ⟨z₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) /
    (‖z₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ : ℂ),
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (z₂_ne_zero x))])⟩

/-- The direction of the second coordinate is continuous. -/
theorem continuous_angle (k : ℤ) : Continuous (angle k) := by
  have h : Continuous fun x : (tube k).exterior =>
      z₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    continuous_z₂.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact Continuous.subtype_mk (h.div (Complex.continuous_ofReal.comp h.norm) fun x =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (z₂_ne_zero x))) _

/-- On the exterior of the untwisted tube the direction of the second coordinate is that of the disc
coordinate. -/
theorem eq_norm_mul_angle {x : (tube 0).exterior} {i : Fin 1} {t : ℝ} {w : ℂ}
    (hx : tube 0 i (t, w) = x) : w = ‖w‖ * angle 0 x := by
  have hρ := inv_pos.2 (rho_pos (t, w))
  have hw : w ≠ 0 := by
    rintro rfl
    have := x.2
    rw [← hx, Tube.apply_mem_exterior_iff, norm_zero] at this
    linarith
  have h2 : z₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      ((rho (t, w))⁻¹ : ℝ) * w := by
    rw [← hx]
    refine (Manifold3.SphereBook.z_tubeFun 0 (t, w)).2.trans ?_
    simp [twist]
  have h3 : (rho (t, w) : ℂ) ≠ 0 := by exact_mod_cast (rho_pos (t, w)).ne'
  have h4 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  show w = ‖w‖ * (_ / _)
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  push_cast
  field_simp

/-- The direction of the second coordinate, turned by an angle that is positive for `‖z₁‖ > 1 / 2`
only. -/
def turnedAngle (x : (tube 0).exterior) : Circle :=
  angle 0 x * Circle.exp (max 0
    (‖z₁ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ - 1 / 2))

/-- The turned direction is continuous. -/
theorem continuous_turnedAngle : Continuous turnedAngle := by
  have h : Continuous fun x : (tube 0).exterior =>
      z₁ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (continuous_angle 0).mul (Circle.exp.continuous.comp (by fun_prop))

/-- The turned direction in the coordinates of the tube. -/
theorem turnedAngle_eq {x : (tube 0).exterior} {i : Fin 1} {t : ℝ} {w : ℂ}
    (hx : tube 0 i (t, w) = x) :
    turnedAngle x = angle 0 x * Circle.exp (max 0 ((√(1 + ‖w‖ ^ 2))⁻¹ - 1 / 2)) := by
  have h : ‖z₁ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ =
      (√(1 + ‖w‖ ^ 2))⁻¹ := by
    rw [← hx]
    exact (norm_z_tubeFun 0 t w).1
  rw [turnedAngle, h]

/-- On the boundary of the exterior the turning angle is not a multiple of `2π`. -/
theorem exp_turn_ne_one : Circle.exp (max 0 ((√(1 + 1 ^ 2))⁻¹ - 1 / 2)) ≠ 1 := by
  intro h
  have h2 : (√(1 + 1 ^ 2))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : 0 < (√(1 + 1 ^ 2))⁻¹ := by positivity
  rw [max_eq_right (by nlinarith), ← Circle.exp_zero, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi := Real.pi_gt_three
  have h3 : (0 : ℝ) < m := by
    have h6 : 1 / 2 < (√(1 + 1 ^ 2))⁻¹ := by nlinarith
    exact pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * (2 * Real.pi)) (by positivity)
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast Int.cast_pos.1 h3
  have h5 : (√(1 + 1 ^ 2))⁻¹ < 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * Real.pi by positivity)]

/-- The coordinates of the points of the disc. -/
theorem norm_disc (z : closedBall (0 : ℂ) 1) :
    ‖((√2 : ℝ) : ℂ)⁻¹ * z‖ ^ 2 = ‖(z : ℂ)‖ ^ 2 / 2 ∧
      ‖(((√2)⁻¹ * √(2 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 - ‖(z : ℂ)‖ ^ 2 / 2 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h : (0 : ℝ) ≤ 2 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  constructor
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      inv_pow, Real.sq_sqrt zero_le_two]
    ring
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt h]
    ring

/-- The disc `z ↦ (z, √(2 - ‖z‖²)) / √2` in the exterior of a standard tube of the great circle; its
boundary runs along the great circle. -/
def disc (k : ℤ) (z : closedBall (0 : ℂ) 1) : (tube k).exterior :=
  ⟨⟨pt (((√2 : ℝ) : ℂ)⁻¹ * z) ((√2)⁻¹ * √(2 - ‖(z : ℂ)‖ ^ 2) : ℝ), pt_mem_sphere (by
    rw [(norm_disc z).1, (norm_disc z).2]
    ring)⟩, mem_exterior_tube k (by
    rw [z₁_pt, z₂_pt, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      (norm_disc z).1, (norm_disc z).2]
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    nlinarith [norm_nonneg (z : ℂ)])⟩

/-- The disc is continuous. -/
theorem continuous_disc (k : ℤ) : Continuous (disc k) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pt.comp (f := fun z :
    closedBall (0 : ℂ) 1 => (((√2 : ℝ) : ℂ)⁻¹ * (z : ℂ), (((√2)⁻¹ * √(2 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ)))
    (by fun_prop)) _) _

/-- The boundary of the disc runs along the great circle, on the boundary of each tube. -/
theorem tube_eq_disc (k : ℤ) (t : ℝ) (h : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1) :
    tube k 0 (t, Complex.exp (-(k * t * Complex.I))) = disc k ⟨Complex.exp (t * Complex.I), h⟩ := by
  have hn : ‖Complex.exp (-(k * t * Complex.I))‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-(k * t))
    push_cast at this
    rwa [neg_mul] at this
  have hρ : rho (t, Complex.exp (-(k * t * Complex.I))) = √2 := by
    rw [rho, hn]
    norm_num
  have htw : twist k (t, Complex.exp (-(k * t * Complex.I))) = 1 := by
    rw [twist, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  apply Subtype.ext
  show tubeFun k (t, Complex.exp (-(k * t * Complex.I))) = pt _ _
  rw [← pt_z₁_z₂ (tubeFun k _)]
  obtain ⟨h1, h2⟩ := Manifold3.SphereBook.z_tubeFun k (t, Complex.exp (-(k * t * Complex.I)))
  rw [h1, h2, hρ, htw, Complex.norm_exp_ofReal_mul_I]
  norm_num

end Published2.LinkExterior
