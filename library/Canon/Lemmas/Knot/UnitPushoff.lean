/-
The push-offs of circles of `ℝ³` to a fixed distance along their fields.
-/
import Canon.Lemmas.Knot.Shift
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.Knot.SeifertDisc

/-!
# Push-offs of circles to a fixed distance

The shifts `Knot.FramedLink.shift` of the plane circle along the radial, the vertical and other
fields are round circles.

## Main results

* `Knot.shift_radialCircle`, `Knot.shift_doubleCircle`, `Knot.shift_inwardCircle`,
  `Knot.shift_verticalCircle`: the shifts of the plane circle along four fields.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- Two positive multiples of points of the plane circle agree only if the factors agree and the
parameters agree modulo `2π`. -/
theorem smul_unknotCurve_injective {r r' s t : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r • unknotCurve s = r' • unknotCurve t) : r = r' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_unknotCurve, norm_unknotCurve, mul_one, mul_one,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at hn
  subst hn
  exact ⟨rfl, unknotCurve_injective (smul_right_injective _ hr.ne' h)⟩

/-- The circle of radius `|r|` around the third coordinate axis in the plane `z = h`, as a knot:
the curve `t ↦ r • (cos t, sin t, 0) + (0, 0, h)`. -/
def roundCircle (r h : ℝ) (hr : r ≠ 0) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => r • unknotCurve t + h • EuclideanSpace.single 2 1)
    (fun _ => (contDiff_unknotCurve.const_smul r).add contDiff_const)
    (fun _ t => by simp only [periodic_unknotCurve t])
    (fun _ t => by
      have hd : HasDerivAt (fun t => r • unknotCurve t +
          h • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
          (r • deriv unknotCurve t) t := by
        have := ((contDiff_unknotCurve.differentiable (by simp)).differentiableAt
          (x := t)).hasDerivAt.const_smul r
        simpa using this.add_const (h • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
      rw [hd.deriv]
      exact smul_ne_zero hr (deriv_unknotCurve_ne_zero t))
    (fun i j s t hst => ⟨Subsingleton.elim i j, by
      have h' : r • unknotCurve s = r • unknotCurve t := add_right_cancel hst
      exact unknotCurve_injective (smul_right_injective _ hr h')⟩)

/-- The point of `roundCircle r h hr` with the parameter `t` is the point of the unknot curve scaled
by `r` and moved by `h` along the third coordinate axis. -/
@[simp] theorem roundCircle_apply (r h : ℝ) (hr : r ≠ 0) (i : Fin 1) (t : ℝ) :
    roundCircle r h hr i t = r • unknotCurve t + h • EuclideanSpace.single 2 1 := rfl

/-- The unknot with the field `(2 cos t, 2 sin t, 0)`: twice the radial field, of length `2`. -/
def doubleCircle : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  FramedLink.withFraming unknot (fun _ t => (2 : ℝ) • unknotCurve t)
    (fun _ => contDiff_unknotCurve.const_smul 2)
    (fun _ t => by simp only [periodic_unknotCurve t])
    (fun _ t c h => unknotCurve_ne_smul_deriv t (2⁻¹ * c) (by
      have h' : (2 : ℝ) • unknotCurve t = c • deriv unknotCurve t := h
      rw [mul_smul, ← h', smul_smul]
      norm_num))

/-- The unknot with the field `(-cos t, -sin t, 0)`, which points to the centre of the circle. -/
def inwardCircle : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  FramedLink.withFraming unknot (fun _ t => -unknotCurve t)
    (fun _ => contDiff_unknotCurve.neg)
    (fun _ t => by simp only [periodic_unknotCurve t])
    (fun _ t c h => unknotCurve_ne_smul_deriv t (-c) (by
      have h' : -unknotCurve t = c • deriv unknotCurve t := h
      rw [neg_smul, ← h', neg_neg]))

/-- The shifts of the plane circle along its radial field are the circles of radius `1 + a`. -/
theorem shift_radialCircle (a t : ℝ) :
    radialCircle.shift 0 a t = (1 + a) • unknotCurve t := by
  show unknotCurve t + (a / ‖unknotCurve t‖) • unknotCurve t = _
  rw [norm_unknotCurve, div_one, add_smul, one_smul]

/-- The shifts of the plane circle along twice its radial field are the circles of radius
`1 + a` as well: only the direction of the field matters. -/
theorem shift_doubleCircle (a t : ℝ) :
    doubleCircle.shift 0 a t = (1 + a) • unknotCurve t := by
  show unknotCurve t + (a / ‖(2 : ℝ) • unknotCurve t‖) • (2 : ℝ) • unknotCurve t = _
  rw [norm_smul, norm_unknotCurve, mul_one, smul_smul, add_smul, one_smul]
  norm_num

/-- The shifts of the plane circle along the field that points to its centre are the circles of
radius `1 - a`; the shift by `1` is the constant curve at the centre. -/
theorem shift_inwardCircle (a t : ℝ) :
    inwardCircle.shift 0 a t = (1 - a) • unknotCurve t := by
  show unknotCurve t + (a / ‖-unknotCurve t‖) • -unknotCurve t = _
  rw [norm_neg, norm_unknotCurve, div_one, sub_smul, one_smul, smul_neg, sub_eq_add_neg]

/-- The shifts of the plane circle along the vertical field are its translates along the third
coordinate axis. -/
theorem shift_verticalCircle (a t : ℝ) :
    verticalCircle.shift 0 a t = unknotCurve t + a • EuclideanSpace.single 2 1 := by
  show unknotCurve t + (a / ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖) •
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = _
  have h1 : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  rw [h1, div_one]

end Knot

end
