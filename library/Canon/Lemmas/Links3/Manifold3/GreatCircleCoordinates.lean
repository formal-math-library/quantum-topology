/-
Complex coordinates on the complement of a great circle in the 3-sphere.
-/
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Links3.Manifold3.GreatCircleComplement
import Canon.Lemmas.Manifold3.OrientedSphere

/-!
# Coordinates on the complement of a great circle

The complement of a great circle is the set of the points of the 3-sphere whose second complex
coordinate is not zero.  The exchange of the two coordinates turns its end inside out.

## Main results

* `Published3.CliffordSplitting.mem_complement_iff`: the complement of the great circle.
* `Published3.CliffordSplitting.zCoord_puncture`, `Published3.CliffordSplitting.wCoord_puncture`:
  the coordinates of the points of its end.
* `Published3.CliffordSplitting.swap_puncture`: the exchange of the coordinates on the end.
-/

noncomputable section

namespace Published3.CliffordSplitting

open Set Knot.SphereTube Kirby
open scoped Manifold ContDiff

/-- The 3-sphere. -/
abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem sphere_ext {x y : S3} (hz : zCoord x = zCoord y) (hw : wCoord x = wCoord y) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

theorem coe_swap (x : S3) : (swapDiffeomorph x : EuclideanSpace ℝ (Fin 4)) =
    Manifold.swapPairs x := rfl

theorem zCoord_swap (x : S3) : zCoord (swapDiffeomorph x) = wCoord x := by
  simp [coe_swap, Manifold.swapPairs_apply, zCoord, wCoord]

theorem wCoord_swap (x : S3) : wCoord (swapDiffeomorph x) = zCoord x := by
  simp [coe_swap, Manifold.swapPairs_apply, zCoord, wCoord]

theorem norm_sq_add_norm_sq (x : S3) : ‖zCoord x‖ ^ 2 + ‖wCoord x‖ ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere x
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [zCoord, wCoord, Real.norm_eq_abs, sq_abs] at h ⊢
  linarith

theorem mem_complement_iff (x : S3) : x ∈ greatCircle.complement ↔ wCoord x ≠ 0 := by
  rw [Knot.Link.mem_complement]
  constructor
  · intro h h0
    have h1 := norm_sq_add_norm_sq x
    rw [h0, norm_zero, zero_pow two_ne_zero, add_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero] at h1
    refine h 0 (zCoord x).arg (sphere_ext ?_ ?_)
    · refine (zCoord_tubeFun 0 _).trans ?_
      have h2 := Complex.norm_mul_exp_arg_mul_I (zCoord x)
      rw [h1] at h2
      simpa [rho] using h2
    · refine (wCoord_tubeFun 0 _).trans ?_
      simp [twist, h0]
  · rintro h i t rfl
    exact h (by simp [wCoord, coe_greatCircle]; rfl)

/-- The coordinates of a point of the thickened torus. -/
theorem zCoord_puncture (q : Circle × Circle) (t : ℝ) :
    zCoord (greatCirclePuncture (q, t)) = ((√(1 + Real.exp (-t) ^ 2))⁻¹ : ℝ) * (q.1 : ℂ) := by
  have h := zCoord_tubeFun 0 ((q.1 : ℂ).arg, Real.exp (-t) • (q.2 : ℂ))
  refine h.trans ?_
  have h1 : ‖Real.exp (-t) • (q.2 : ℂ)‖ = Real.exp (-t) := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h2 := Complex.norm_mul_exp_arg_mul_I (q.1 : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h2
  rw [rho, h1, h2]

theorem wCoord_puncture (q : Circle × Circle) (t : ℝ) :
    wCoord (greatCirclePuncture (q, t)) =
      ((√(1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t) : ℝ) * (q.2 : ℂ) := by
  have h := wCoord_tubeFun 0 ((q.1 : ℂ).arg, Real.exp (-t) • (q.2 : ℂ))
  refine h.trans ?_
  have h1 : ‖Real.exp (-t) • (q.2 : ℂ)‖ = Real.exp (-t) := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [rho, h1, twist]
  simp [mul_assoc]

theorem normSq_zCoord_puncture (q : Circle × Circle) (t : ℝ) :
    Complex.normSq (zCoord (greatCirclePuncture (q, t))) = (1 + Real.exp (-t) ^ 2)⁻¹ := by
  rw [zCoord_puncture, Complex.normSq_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal,
    ← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem normSq_wCoord_puncture (q : Circle × Circle) (t : ℝ) :
    Complex.normSq (wCoord (greatCirclePuncture (q, t))) =
      (1 + Real.exp (-t) ^ 2)⁻¹ * Real.exp (-t) ^ 2 := by
  rw [wCoord_puncture, Complex.normSq_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal,
    mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), sq (Real.exp (-t))]

theorem sqrt_exp (t : ℝ) : √(1 + Real.exp t ^ 2) = Real.exp t * √(1 + Real.exp (-t) ^ 2) := by
  have h : 1 + Real.exp t ^ 2 = Real.exp t ^ 2 * (1 + Real.exp (-t) ^ 2) := by
    rw [mul_add, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos t).le]

/-- The exchange of the coordinates turns the thickened torus inside out. -/
theorem swap_puncture (q : Circle × Circle) (t : ℝ) :
    swapDiffeomorph (greatCirclePuncture (q.swap, -t)) = greatCirclePuncture (q, t) := by
  have h1 := Real.exp_pos t
  have h2 : √(1 + Real.exp (-t) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine sphere_ext ?_ ?_
  · rw [zCoord_swap, wCoord_puncture, zCoord_puncture, neg_neg, sqrt_exp t]
    congr 2
    field_simp
  · rw [wCoord_swap, wCoord_puncture, zCoord_puncture, neg_neg, sqrt_exp t, Real.exp_neg t]
    congr 2
    rw [Real.exp_neg] at h2
    field_simp

/-- The points off both great circles are those of the thickened torus. -/
theorem exists_puncture {x : S3} (hz : zCoord x ≠ 0) (hw : wCoord x ≠ 0) :
    ∃ p, greatCirclePuncture p = x := by
  have hz' := norm_pos_iff.2 hz
  have hw' := norm_pos_iff.2 hw
  have h1 : Real.exp (-Real.log (‖zCoord x‖ / ‖wCoord x‖)) = ‖wCoord x‖ / ‖zCoord x‖ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hz' hw'), inv_div]
  have h2 : (√(1 + (‖wCoord x‖ / ‖zCoord x‖) ^ 2))⁻¹ = ‖zCoord x‖ := by
    have h3 : 1 + (‖wCoord x‖ / ‖zCoord x‖) ^ 2 = (‖zCoord x‖⁻¹) ^ 2 := by
      have h4 := norm_sq_add_norm_sq x
      field_simp
      linarith
    rw [h3, Real.sqrt_sq (inv_pos.2 hz').le, inv_inv]
  refine ⟨((Circle.exp (zCoord x).arg, Circle.exp (wCoord x).arg),
    Real.log (‖zCoord x‖ / ‖wCoord x‖)), sphere_ext ?_ ?_⟩
  · rw [zCoord_puncture, h1, h2, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  · rw [wCoord_puncture, h1, h2, mul_div_cancel₀ _ hz'.ne', Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]

/-- The points off the great circle, and their images under the exchange of the coordinates. -/
def incl (x : Σ _ : Bool, greatCircleComplement.carrier) : S3 :=
  cond x.1 (swapDiffeomorph x.2.1) x.2.1

theorem incl_surjective : Function.Surjective incl := by
  intro x
  by_cases h : wCoord x = 0
  · have h1 : zCoord x ≠ 0 := fun h1 => by
      have h2 := norm_sq_add_norm_sq x
      simp [h, h1] at h2
    refine ⟨⟨true, swapDiffeomorph x, (mem_complement_iff _).2 (by rwa [wCoord_swap])⟩, ?_⟩
    exact sphere_ext ((zCoord_swap _).trans (wCoord_swap _)) ((wCoord_swap _).trans (zCoord_swap _))
  · exact ⟨⟨false, x, (mem_complement_iff _).2 h⟩, rfl⟩

/-- The 3-sphere is compact. -/
instance : CompactSpace Manifold3.orientedSphere.carrier := inferInstanceAs (CompactSpace S3)

/-- The 3-sphere, as a manifold without ends. -/
abbrev threeSphere : TorusEndedManifold.{0} Empty := .ofClosed Manifold3.orientedSphere

end Published3.CliffordSplitting
