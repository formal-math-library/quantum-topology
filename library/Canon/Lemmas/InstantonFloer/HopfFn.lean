/-
The function `z₁ z₂` is a defining function of the Hopf link of two great circles.
-/
import Canon.InstantonFloer.Orbifold
import Canon.Lemmas.InstantonFloer.GreatHopf

/-!
# A defining function of the Hopf link of two great circles

In the complex coordinates `z₁ = x₀ + x₁ i` and `z₂ = x₂ + x₃ i` of the quaternion
`x = z₁ + z₂ j`, the function `z₁ z₂` is a defining function of the Hopf link of the great
circles `z₂ = 0` and `z₁ = 0`: on the unit sphere it vanishes exactly on the two circles, and
its differential has rank two there.

## Main results

* `SingularInstanton.im_frameDeriv_hopfFn`: the imaginary part of `e₂(ζ) conj(e₃(ζ))` for
  `ζ = z₁ z₂`.
* `SingularInstanton.isDefiningFunction_hopfFn`: `z₁ z₂` is a defining function of the Hopf link.
-/

open scoped Quaternion ComplexConjugate
open Metric

namespace SingularInstanton

/-- For `ζ = z₁ z₂` the derivatives along `e₂` and `e₃` span the complex plane where
`|z₁| ≠ |z₂|`: the imaginary part of `e₂(ζ) conj(e₃(ζ))` is `|z₂|⁴ - |z₁|⁴`. -/
theorem im_frameDeriv_hopfFn (x : ℍ[ℝ]) :
    (frameDeriv 1 hopfFn x * conj (frameDeriv 2 hopfFn x)).im =
      ‖coordTwo x‖ ^ 4 - ‖coordOne x‖ ^ 4 := by
  have e1 : ‖coordOne x‖ ^ 4 = (‖coordOne x‖ ^ 2) ^ 2 := by ring
  have e2 : ‖coordTwo x‖ ^ 4 = (‖coordTwo x‖ ^ 2) ^ 2 := by ring
  rw [frameDeriv_hopfFn_one, frameDeriv_hopfFn_two, e1, e2, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [sq]
  ring

/-- An example: `ζ = z₁ z₂` is a defining function of the Hopf link of the two great circles
`z₂ = 0` and `z₁ = 0`. -/
theorem isDefiningFunction_hopfFn : IsDefiningFunction greatHopf hopfFn := by
  refine ⟨SmoothOn.of_contDiff contDiff_hopfFn subset_rfl,
    fun x hx => (exists_eq_greatHopf_link_iff hx).symm, fun i t => ⟨1, 2, ?_⟩⟩
  have hn : ‖toQuaternion (greatHopf.link i t)‖ ^ 2 = 1 := by
    have h := greatCircle_mem_sphere i t
    rw [mem_sphere_zero_iff_norm] at h
    have h4 := Knot.norm_sq_eq_sum_four (greatCircle i t)
    rw [h, one_pow] at h4
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    exact h4.symm
  rw [im_frameDeriv_hopfFn]
  rw [norm_sq_eq_coord] at hn
  fin_cases i
  · have h2 : coordTwo (toQuaternion (greatHopf.link 0 t)) = 0 := coordTwo_greatCircle_zero t
    show ‖coordTwo (toQuaternion (greatHopf.link 0 t))‖ ^ 4 -
      ‖coordOne (toQuaternion (greatHopf.link 0 t))‖ ^ 4 ≠ 0
    have hn' : ‖coordOne (toQuaternion (greatHopf.link 0 t))‖ ^ 2 +
      ‖coordTwo (toQuaternion (greatHopf.link 0 t))‖ ^ 2 = 1 := hn
    rw [h2, norm_zero] at hn' ⊢
    intro h
    nlinarith
  · have h1 : coordOne (toQuaternion (greatHopf.link 1 t)) = 0 := coordOne_greatCircle_one t
    show ‖coordTwo (toQuaternion (greatHopf.link 1 t))‖ ^ 4 -
      ‖coordOne (toQuaternion (greatHopf.link 1 t))‖ ^ 4 ≠ 0
    have hn' : ‖coordOne (toQuaternion (greatHopf.link 1 t))‖ ^ 2 +
      ‖coordTwo (toQuaternion (greatHopf.link 1 t))‖ ^ 2 = 1 := hn
    rw [h1, norm_zero] at hn' ⊢
    intro h
    nlinarith

end SingularInstanton
