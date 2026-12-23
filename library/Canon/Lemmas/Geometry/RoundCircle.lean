/-
Round circles in the plane and on the unit sphere of Euclidean 3-space, with their tangent
directions.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Round circles in the plane and on the unit sphere

The circle of radius `r` at height `h` around the vertical axis of Euclidean 3-space, run through
at unit speed, with its velocity, its acceleration and two unit normal fields: the radial one,
which is tangent to the horizontal plane, and the one that is tangent to the unit sphere and
points to the north pole.  The file also describes the tangent directions of the plane `z = 0`
and of the unit sphere, and computes orthogonal projections to their spans.
-/

open scoped InnerProductSpace ContDiff Topology

open Filter

noncomputable section

namespace EuclideanSurface

/-- The plane `z = 0` in Euclidean 3-space. -/
def plane : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0}

/-- The circle of radius `r` at height `h` around the vertical axis, as a curve of unit speed. -/
def circle (r h s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos (s / r), r * Real.sin (s / r), h]

/-- The velocity of the circle of radius `r`. -/
def circleVelocity (r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin (s / r), Real.cos (s / r), 0]

/-- The acceleration of the circle of radius `r`. -/
def circleAcceleration (r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.cos (s / r) / r, -Real.sin (s / r) / r, 0]

/-- The horizontal unit vector that points away from the vertical axis at the point of parameter
`s` of a circle of radius `r`. -/
def radialNormal (r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (s / r), Real.sin (s / r), 0]

/-- The unit vector at the point of parameter `s` of the circle of radius `r` at height `h` on the
unit sphere that is tangent to the sphere, perpendicular to the circle and points to the north
pole. -/
def northNormal (r h s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-h * Real.cos (s / r), -h * Real.sin (s / r), r]

/-- The derivative of a curve in Euclidean 3-space that is given by its three coordinates. -/
theorem hasDerivAt_vec3 {a b c : ℝ → ℝ} {a' b' c' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun s => (!₂[a s, b s, c s] : EuclideanSpace ℝ (Fin 3))) !₂[a', b', c'] s := by
  have h : HasDerivAt (fun s => ![a s, b s, c s]) ![a', b', c'] s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 =>
    ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

/-- The velocity of the circle of radius `r`, run through at unit speed. -/
theorem hasDerivAt_circle {r : ℝ} (hr : r ≠ 0) (h s : ℝ) :
    HasDerivAt (circle r h) (circleVelocity r s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hc : HasDerivAt (fun s : ℝ => r * Real.cos (s / r)) (-Real.sin (s / r)) s := by
    have h2 := ((Real.hasDerivAt_cos (s / r)).comp s h1).const_mul r
    have h3 : HasDerivAt (fun s : ℝ => r * Real.cos (s / r))
        (r * (-Real.sin (s / r) * (1 / r))) s := h2
    have e : r * (-Real.sin (s / r) * (1 / r)) = -Real.sin (s / r) := by field_simp
    rw [e] at h3
    exact h3
  have hs : HasDerivAt (fun s : ℝ => r * Real.sin (s / r)) (Real.cos (s / r)) s := by
    have h2 := ((Real.hasDerivAt_sin (s / r)).comp s h1).const_mul r
    have h3 : HasDerivAt (fun s : ℝ => r * Real.sin (s / r))
        (r * (Real.cos (s / r) * (1 / r))) s := h2
    have e : r * (Real.cos (s / r) * (1 / r)) = Real.cos (s / r) := by field_simp
    rw [e] at h3
    exact h3
  exact hasDerivAt_vec3 hc hs (hasDerivAt_const s h)

/-- The derivative of the velocity of the circle is its acceleration. -/
theorem hasDerivAt_circleVelocity (r s : ℝ) :
    HasDerivAt (circleVelocity r) (circleAcceleration r s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hs : HasDerivAt (fun s : ℝ => -Real.sin (s / r)) (-Real.cos (s / r) / r) s := by
    have h2 := ((Real.hasDerivAt_sin (s / r)).comp s h1).neg
    have h3 : HasDerivAt (fun s : ℝ => -Real.sin (s / r)) (-(Real.cos (s / r) * (1 / r))) s :=
      h2
    have e : -(Real.cos (s / r) * (1 / r)) = -Real.cos (s / r) / r := by ring
    rw [e] at h3
    exact h3
  have hc : HasDerivAt (fun s : ℝ => Real.cos (s / r)) (-Real.sin (s / r) / r) s := by
    have h2 := (Real.hasDerivAt_cos (s / r)).comp s h1
    have h3 : HasDerivAt (fun s : ℝ => Real.cos (s / r)) (-Real.sin (s / r) * (1 / r)) s := h2
    have e : -Real.sin (s / r) * (1 / r) = -Real.sin (s / r) / r := by ring
    rw [e] at h3
    exact h3
  exact hasDerivAt_vec3 hs hc (hasDerivAt_const s (0 : ℝ))

/-- The derivative of the circle of radius `r` is its velocity field. -/
theorem deriv_circle {r : ℝ} (hr : r ≠ 0) (h : ℝ) : deriv (circle r h) = circleVelocity r :=
  funext fun s => (hasDerivAt_circle hr h s).deriv

/-- The derivative of the velocity field of the circle is its acceleration field. -/
theorem deriv_circleVelocity (r : ℝ) : deriv (circleVelocity r) = circleAcceleration r :=
  funext fun s => (hasDerivAt_circleVelocity r s).deriv

/-- The second derivative of the circle of radius `r` is its acceleration field. -/
theorem deriv_deriv_circle {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    deriv (deriv (circle r h)) = circleAcceleration r := by
  rw [deriv_circle hr, deriv_circleVelocity]

/-- The circle is a smooth curve. -/
theorem contDiff_circle (r h : ℝ) : ContDiff ℝ ∞ (circle r h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const r))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const r))
  · exact contDiff_const

/-- The inner product of two vectors of Euclidean 3-space in coordinates. -/
theorem inner_vec3 (a b c a' b' c' : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[a', b', c']⟫_ℝ = a * a' + b * b' + c * c' := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- The norm of a vector of Euclidean 3-space in coordinates. -/
theorem norm_vec3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The circle is run through at unit speed. -/
theorem norm_circleVelocity (r s : ℝ) : ‖circleVelocity r s‖ = 1 := by
  rw [circleVelocity, norm_vec3]
  have h := Real.sin_sq_add_cos_sq (s / r)
  rw [show (-Real.sin (s / r)) ^ 2 + Real.cos (s / r) ^ 2 + (0 : ℝ) ^ 2 = 1 by linarith,
    Real.sqrt_one]

/-- The radial normal is a unit vector. -/
theorem norm_radialNormal (r s : ℝ) : ‖radialNormal r s‖ = 1 := by
  rw [radialNormal, norm_vec3]
  have h := Real.sin_sq_add_cos_sq (s / r)
  rw [show Real.cos (s / r) ^ 2 + Real.sin (s / r) ^ 2 + (0 : ℝ) ^ 2 = 1 by linarith,
    Real.sqrt_one]

/-- On the unit sphere the normal that points to the north pole is a unit vector. -/
theorem norm_northNormal {r h : ℝ} (hrh : r ^ 2 + h ^ 2 = 1) (s : ℝ) :
    ‖northNormal r h s‖ = 1 := by
  rw [northNormal, norm_vec3]
  have h1 := Real.sin_sq_add_cos_sq (s / r)
  rw [show (-h * Real.cos (s / r)) ^ 2 + (-h * Real.sin (s / r)) ^ 2 + r ^ 2 = 1 by
    nlinarith, Real.sqrt_one]

/-- The distance from the origin to the points of the circle of radius `r` at height `h`. -/
theorem norm_circle (r h s : ℝ) : ‖circle r h s‖ = Real.sqrt (r ^ 2 + h ^ 2) := by
  rw [circle, norm_vec3]
  have h1 := Real.sin_sq_add_cos_sq (s / r)
  congr 1
  nlinarith

/-- The radial normal is perpendicular to the circle. -/
theorem inner_circleVelocity_radialNormal (r s : ℝ) :
    ⟪circleVelocity r s, radialNormal r s⟫_ℝ = 0 := by
  rw [circleVelocity, radialNormal, inner_vec3]
  ring

/-- The normal that points to the north pole is perpendicular to the circle. -/
theorem inner_circleVelocity_northNormal (r h s : ℝ) :
    ⟪circleVelocity r s, northNormal r h s⟫_ℝ = 0 := by
  rw [circleVelocity, northNormal, inner_vec3]
  ring

/-- The normal that points to the north pole is perpendicular to the position vector: on the unit
sphere it is tangent to the sphere. -/
theorem inner_circle_northNormal (r h s : ℝ) : ⟪circle r h s, northNormal r h s⟫_ℝ = 0 := by
  rw [circle, northNormal, inner_vec3]
  have h1 := Real.sin_sq_add_cos_sq (s / r)
  linear_combination (-r * h) * h1

/-- The acceleration of the circle of radius `r` has component `-1 / r` along the radial
normal. -/
theorem inner_circleAcceleration_radialNormal (r s : ℝ) :
    ⟪circleAcceleration r s, radialNormal r s⟫_ℝ = -1 / r := by
  rw [circleAcceleration, radialNormal, inner_vec3]
  have h := Real.sin_sq_add_cos_sq (s / r)
  have e : -Real.cos (s / r) / r * Real.cos (s / r) + -Real.sin (s / r) / r * Real.sin (s / r) +
      0 * 0 = -(Real.sin (s / r) ^ 2 + Real.cos (s / r) ^ 2) / r := by ring
  rw [e, h]

/-- The acceleration of the circle is perpendicular to its velocity. -/
theorem inner_circleAcceleration_circleVelocity (r s : ℝ) :
    ⟪circleAcceleration r s, circleVelocity r s⟫_ℝ = 0 := by
  rw [circleAcceleration, circleVelocity, inner_vec3]
  ring

/-- The velocity field of the circle is continuous. -/
theorem continuous_circleVelocity (r : ℝ) : Continuous (circleVelocity r) := by
  have h : ContDiff ℝ 0 (circleVelocity r) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact ((Real.contDiff_sin (n := 0)).comp (contDiff_id.div_const r)).neg
    · exact (Real.contDiff_cos (n := 0)).comp (contDiff_id.div_const r)
    · exact contDiff_const
  exact h.continuous

/-- The radial normal field is continuous. -/
theorem continuous_radialNormal (r : ℝ) : Continuous (radialNormal r) := by
  have h : ContDiff ℝ 0 (radialNormal r) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (Real.contDiff_cos (n := 0)).comp (contDiff_id.div_const r)
    · exact (Real.contDiff_sin (n := 0)).comp (contDiff_id.div_const r)
    · exact contDiff_const
  exact h.continuous

/-- The normal field that points to the north pole is continuous. -/
theorem continuous_northNormal (r h : ℝ) : Continuous (northNormal r h) := by
  have h : ContDiff ℝ 0 (northNormal r h) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul ((Real.contDiff_cos (n := 0)).comp (contDiff_id.div_const r))
    · exact contDiff_const.mul ((Real.contDiff_sin (n := 0)).comp (contDiff_id.div_const r))
    · exact contDiff_const
  exact h.continuous

/-- A shift of the parameter by `2 π r` is a shift of the angle by `2 π`. -/
theorem add_div_self {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    (s + 2 * Real.pi * r) / r = s / r + 2 * Real.pi := by
  field_simp

/-- A circle of radius `r` closes up after the length `2 π r`. -/
theorem periodic_circle {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    Function.Periodic (circle r h) (2 * Real.pi * r) := fun s => by
  rw [circle, circle, add_div_self hr, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity field of a circle of radius `r` is a field along the closed circle. -/
theorem periodic_circleVelocity {r : ℝ} (hr : r ≠ 0) :
    Function.Periodic (circleVelocity r) (2 * Real.pi * r) := fun s => by
  rw [circleVelocity, circleVelocity, add_div_self hr, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The radial normal field is a field along the closed circle. -/
theorem periodic_radialNormal {r : ℝ} (hr : r ≠ 0) :
    Function.Periodic (radialNormal r) (2 * Real.pi * r) := fun s => by
  rw [radialNormal, radialNormal, add_div_self hr, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The normal field that points to the north pole is a field along the closed circle. -/
theorem periodic_northNormal {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    Function.Periodic (northNormal r h) (2 * Real.pi * r) := fun s => by
  rw [northNormal, northNormal, add_div_self hr, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A circle of positive radius does not meet itself before it closes up. -/
theorem injOn_circle {r : ℝ} (hr : 0 < r) (h : ℝ) :
    Set.InjOn (circle r h) (Set.Ico 0 (2 * Real.pi * r)) := by
  intro s hs s' hs' e
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  simp only [circle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have hc : Real.cos (s / r) = Real.cos (s' / r) := mul_left_cancel₀ hr.ne' e0
  have hsn : Real.sin (s / r) = Real.sin (s' / r) := mul_left_cancel₀ hr.ne' e1
  have ha : ((s / r : ℝ) : Real.Angle) = ((s' / r : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj hc hsn
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have b1 : 0 ≤ s / r := div_nonneg hs.1 hr.le
  have b2 : s / r < 2 * Real.pi := by
    rw [div_lt_iff₀ hr]
    exact hs.2
  have b1' : 0 ≤ s' / r := div_nonneg hs'.1 hr.le
  have b2' : s' / r < 2 * Real.pi := by
    rw [div_lt_iff₀ hr]
    exact hs'.2
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by
      refine lt_of_not_ge fun hcon => ?_
      nlinarith
    have h2 : (-1 : ℝ) < k := by
      refine lt_of_not_ge fun hcon => ?_
      nlinarith
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  field_simp at hk
  exact hk

/-- A circle at height `0` lies in the plane `z = 0`. -/
theorem circle_mem_plane (r s : ℝ) : circle r 0 s ∈ plane := by
  simp [plane, circle]

/-- The circle of radius `r` at height `h` lies on the unit sphere if `r ^ 2 + h ^ 2 = 1`. -/
theorem circle_mem_sphere {r h : ℝ} (hrh : r ^ 2 + h ^ 2 = 1) (s : ℝ) :
    circle r h s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_circle, hrh, Real.sqrt_one]

/-- The velocity of a curve in a set is a tangent direction of the set. -/
theorem mem_tangentConeAt_of_hasDerivAt {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hc : HasDerivAt c v t) (hS : ∀ u, c u ∈ S) : v ∈ tangentConeAt ℝ S (c t) := by
  refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun u => u⁻¹) (fun u => c (t + u) - c t) ?_
    (Eventually.of_forall fun u => ?_) (hasDerivAt_iff_tendsto_slope_zero.1 hc)
  · have h0 : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 (t + 0)) := (continuous_const_add t).tendsto 0
    rw [add_zero] at h0
    have h1 : Tendsto (fun u : ℝ => c (t + u) - c t) (𝓝 0) (𝓝 (c t - c t)) :=
      (hc.continuousAt.tendsto.comp h0).sub tendsto_const_nhds
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · rw [add_sub_cancel]
    exact hS _

/-- The tangent directions of the plane `z = 0` are horizontal. -/
theorem apply_two_eq_zero_of_mem_tangentConeAt_plane {p v : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ plane) (hv : v ∈ tangentConeAt ℝ plane p) : v 2 = 0 := by
  obtain ⟨c, d, -, hd, hcd⟩ := mem_tangentConeAt_iff_exists_seq.1 hv
  have h1 : Tendsto (fun n => (c n • d n) 2) atTop (𝓝 (v 2)) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto v).comp hcd
  refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
  filter_upwards [hd] with n hn
  have h2 : d n 2 = 0 := by
    have h3 : p 2 + d n 2 = 0 := hn
    rw [show p 2 = 0 from hp, zero_add] at h3
    exact h3
  simp [h2]

/-- Every horizontal vector is a tangent direction of the plane `z = 0`. -/
theorem mem_tangentConeAt_plane {p v : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane)
    (hv : v 2 = 0) : v ∈ tangentConeAt ℝ plane p := by
  have hseg : segment ℝ p (p + v) ⊆ plane := by
    rintro x ⟨a, b, -, -, -, rfl⟩
    have h1 : p 2 = 0 := hp
    simp [plane, h1, hv]
  simpa using mem_tangentConeAt_of_segment_subset hseg

/-- The tangent directions of the unit sphere at `p` are perpendicular to `p`. -/
theorem inner_eq_zero_of_mem_tangentConeAt_sphere {p v : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1)
    (hv : v ∈ tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) :
    ⟪p, v⟫_ℝ = 0 := by
  obtain ⟨c, d, hd0, hd, hcd⟩ := mem_tangentConeAt_iff_exists_seq.1 hv
  have h1 : Tendsto (fun n => ⟪p, c n • d n⟫_ℝ) atTop (𝓝 ⟪p, v⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto v |>.comp hcd
  have h2 : Tendsto (fun n => -(1 / 2 : ℝ) * ⟪c n • d n, d n⟫_ℝ) atTop
      (𝓝 (-(1 / 2 : ℝ) * ⟪v, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ)) :=
    (hcd.inner hd0).const_mul _
  rw [inner_zero_right, mul_zero] at h2
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hd] with n hn
  have h3 : ‖p + d n‖ = 1 := mem_sphere_zero_iff_norm.1 hn
  have h4 : ‖p + d n‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, d n⟫_ℝ + ‖d n‖ ^ 2 := norm_add_sq_real p (d n)
  rw [h3, hp] at h4
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h5 : ⟪p, d n⟫_ℝ = -(1 / 2 : ℝ) * ‖d n‖ ^ 2 := by linarith
  rw [h5]
  ring

/-- Every unit vector perpendicular to the point `p` of the unit sphere is a tangent direction
of the sphere at `p`: it is the velocity of a great circle. -/
theorem mem_tangentConeAt_sphere {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : ⟪p, v⟫_ℝ = 0) :
    v ∈ tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos t • p + Real.sin t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.cos t • p + Real.sin t • v)
        ((-Real.sin 0) • p + Real.cos 0 • v) 0 :=
      ((Real.hasDerivAt_cos 0).smul_const p).add ((Real.hasDerivAt_sin 0).smul_const v)
    rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul] at h1
    exact h1
  have hS : ∀ t : ℝ, Real.cos t • p + Real.sin t • v ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm]
    have h2 : ‖Real.cos t • p + Real.sin t • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hp, hv, real_inner_smul_left,
        real_inner_smul_right, hpv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
        sq_abs]
      have := Real.sin_sq_add_cos_sq t
      linarith
    have h3 : 0 ≤ ‖Real.cos t • p + Real.sin t • v‖ := norm_nonneg _
    nlinarith
  have h := mem_tangentConeAt_of_hasDerivAt hc hS
  simpa using h

/-- The span of the tangent directions of the plane `z = 0` at one of its points consists of the
vectors with vanishing third coordinate. -/
theorem mem_span_tangentConeAt_plane_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane) :
    v ∈ Submodule.span ℝ (tangentConeAt ℝ plane p) ↔ v 2 = 0 := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span (mem_tangentConeAt_plane hp hv)⟩
  have hle : Submodule.span ℝ (tangentConeAt ℝ plane p) ≤
      LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := by
    rw [Submodule.span_le]
    intro x hx
    exact apply_two_eq_zero_of_mem_tangentConeAt_plane hp hx
  exact hle hv

/-- The span of the tangent directions of the plane `z = 0` at one of its points is a plane. -/
theorem finrank_span_tangentConeAt_plane {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane) :
    Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ plane p)) = 2 := by
  have he : Submodule.span ℝ (tangentConeAt ℝ plane p) =
      LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap :=
    Submodule.ext fun v => mem_span_tangentConeAt_plane_iff hp
  have hs : Function.Surjective (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := fun c => ⟨!₂[0, 0, c], by simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at h
  rw [he]
  omega

/-- The span of the tangent directions of the unit sphere at one of its points `p` consists of
the vectors perpendicular to `p`. -/
theorem mem_span_tangentConeAt_sphere_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    v ∈ Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) ↔
      ⟪p, v⟫_ℝ = 0 := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have hle : Submodule.span ℝ
        (tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) ≤
        (Submodule.span ℝ {p})ᗮ := by
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (inner_eq_zero_of_mem_tangentConeAt_sphere hp hx)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hv)
  · by_cases h0 : v = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have h1 : ‖v‖⁻¹ • v ∈ tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p :=
        mem_tangentConeAt_sphere hp
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
          (by rw [real_inner_smul_right, hv, mul_zero])
      have h2 : v = ‖v‖ • ‖v‖⁻¹ • v := by
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

/-- The span of the tangent directions of the unit sphere at one of its points is a plane. -/
theorem finrank_span_tangentConeAt_sphere {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ
      (tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p)) = 2 := by
  have he : Submodule.span ℝ
      (tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) =
      (Submodule.span ℝ {p})ᗮ :=
    Submodule.ext fun v => (mem_span_tangentConeAt_sphere_iff hp).trans
      Submodule.mem_orthogonal_singleton_iff_inner_right.symm
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  have hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [he]
  exact Submodule.finrank_orthogonal_span_singleton hp0

/-- The orthogonal projection to a subspace does not change the inner product with a vector of
the subspace. -/
theorem inner_starProjection_of_mem {K : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (w : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)} (hn : n ∈ K) :
    ⟪K.starProjection w, n⟫_ℝ = ⟪w, n⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero w n hn
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- A point `s ↦ (r cos (s / r), r sin (s / r), h)` of a circle of positive radius `r` comes back
to its starting point exactly at the multiples of `2 π r`. -/
theorem circle_eq_circle_zero_iff {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    circle r h s = circle r h 0 ↔ ∃ k : ℤ, s = k * (2 * Real.pi * r) := by
  constructor
  · intro e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    simp only [circle, PiLp.toLp_apply, Matrix.cons_val_zero, zero_div, Real.cos_zero,
      mul_one] at e0
    have hc : Real.cos (s / r) = 1 := by
      have h1 : r * Real.cos (s / r) = r * 1 := by rw [mul_one]; exact e0
      exact mul_left_cancel₀ hr.ne' h1
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    refine ⟨k, ?_⟩
    field_simp at hk
    linarith
  · rintro ⟨k, rfl⟩
    have h1 := (periodic_circle hr.ne' h).int_mul k 0
    rw [zero_add] at h1
    exact h1

/-- The orthogonal projection of `w` to the span of a set `T` of vectors is `u`, if `u` lies in
the span and `w - u` is perpendicular to `T`. -/
theorem starProjection_span_eq {T : Set (EuclideanSpace ℝ (Fin 3))}
    {w u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ Submodule.span ℝ T)
    (h : ∀ v ∈ T, ⟪w - u, v⟫_ℝ = 0) : (Submodule.span ℝ T).starProjection w = u := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu fun v hv => ?_
  have hle : Submodule.span ℝ T ≤ (Submodule.span ℝ {w - u})ᗮ := by
    rw [Submodule.span_le]
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h x hx)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hv)

/-- The acceleration of a horizontal circle is tangent to the plane `z = 0`. -/
theorem starProjection_plane_circleAcceleration (r s : ℝ) :
    (Submodule.span ℝ (tangentConeAt ℝ plane (circle r 0 s))).starProjection
      (circleAcceleration r s) = circleAcceleration r s := by
  refine starProjection_span_eq (Submodule.subset_span (mem_tangentConeAt_plane
    (circle_mem_plane r s) ?_)) fun v _ => ?_
  · simp [circleAcceleration]
  · rw [sub_self, inner_zero_left]

/-- The part tangent to the unit sphere of the acceleration of the circle of radius `r` at height
`h` on the sphere is `h / r` times the unit normal of the circle that points to the north
pole. -/
theorem starProjection_sphere_circleAcceleration {r h : ℝ} (hr : r ≠ 0)
    (hrh : r ^ 2 + h ^ 2 = 1) (s : ℝ) :
    (Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (circle r h s))).starProjection (circleAcceleration r s) = (h / r) • northNormal r h s := by
  have hp : ‖circle r h s‖ = 1 := by rw [norm_circle, hrh, Real.sqrt_one]
  refine starProjection_span_eq (Submodule.smul_mem _ _ (Submodule.subset_span
    (mem_tangentConeAt_sphere hp (norm_northNormal hrh s) (inner_circle_northNormal r h s))))
    fun v hv => ?_
  have h1 : circleAcceleration r s - (h / r) • northNormal r h s = -circle r h s := by
    have h2 : h ^ 2 = 1 - r ^ 2 := by linarith
    ext i
    fin_cases i
    · simp [circleAcceleration, northNormal, circle]
      field_simp
      rw [h2]
      ring
    · simp [circleAcceleration, northNormal, circle]
      field_simp
      rw [h2]
      ring
    · simp [circleAcceleration, northNormal, circle]
      field_simp
  rw [h1, inner_neg_left, inner_eq_zero_of_mem_tangentConeAt_sphere hp hv, neg_zero]

end EuclideanSurface
