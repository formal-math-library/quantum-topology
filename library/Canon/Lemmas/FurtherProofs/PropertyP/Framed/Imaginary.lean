/-
The parts of quaternions and of twisted functions, and the action of the group on their values.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Real and imaginary parts

## Main definitions

* `FurtherProofs.PropertyP.realPart`, `FurtherProofs.PropertyP.imaginaryPart`: the parts of a
  quaternion as linear maps.
* `FurtherProofs.PropertyP.conjugation`: the conjugation of quaternions as a linear map.
* `FurtherProofs.PropertyP.twistValue q g`: the action of the group on the values of functions.

## Main results

* `FurtherProofs.PropertyP.IsTwisted.re_smul`, `FurtherProofs.PropertyP.IsTwisted.im`: the parts
  of a twisted function.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The real part of a quaternion. -/
def realPart : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v.re
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }

/-- The imaginary part of a quaternion. -/
def imaginaryPart : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v.im
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }

@[simp]
theorem realPart_apply (v : ℍ[ℝ]) : realPart v = v.re := rfl

@[simp]
theorem imaginaryPart_apply (v : ℍ[ℝ]) : imaginaryPart v = v.im := rfl

/-- The conjugation of quaternions. -/
def conjugation : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }

@[simp]
theorem conjugation_apply (v : ℍ[ℝ]) : conjugation v = star v := rfl

theorem re_im (v : ℍ[ℝ]) : v.im.re = 0 := rfl

theorem eq_im {v : ℍ[ℝ]} (hv : v.re = 0) : v.im = v := by
  ext <;> simp [hv]

/-- The parts of a quaternion are orthogonal. -/
theorem sq_re_add_sq_norm_im (v : ℍ[ℝ]) : v.re ^ 2 + ‖v.im‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [sq ‖v.im‖, sq ‖v‖, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  ring

theorem norm_im_le (v : ℍ[ℝ]) : ‖v.im‖ ≤ ‖v‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_re_add_sq_norm_im v, sq_nonneg v.re]) (norm_nonneg v) |>.2

theorem abs_re_le_norm (v : ℍ[ℝ]) : |v.re| ≤ ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [sq_re_add_sq_norm_im v, sq_nonneg ‖v.im‖]) (norm_nonneg v)

/-- The action of the group of a twist on the values of functions. -/
def twistValue {G : Type*} (q : G → ℍ[ℝ]) (g : G) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹

@[simp]
theorem twistValue_apply {G : Type*} (q : G → ℍ[ℝ]) (g : G) (v : ℍ[ℝ]) :
    twistValue q g v = q g * v * (q g)⁻¹ := rfl

variable {M G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {f : M → ℍ[ℝ]}

/-- The real part of a twisted function is invariant. -/
theorem IsTwisted.re_smul (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) (g : G) (x : M) :
    (f (g • x)).re = (f x).re := by
  rw [hf g x, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (hq g), one_mul]

/-- The imaginary part of a twisted function is twisted. -/
theorem IsTwisted.im (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) : IsTwisted q fun x => (f x).im :=
  fun g x => by
    have h1 : (q g * (f x).im * (q g)⁻¹).re = 0 := by
      rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (hq g), one_mul, re_im]
    have h2 : f (g • x) = ((f x).re : ℍ[ℝ]) + q g * (f x).im * (q g)⁻¹ := by
      rw [hf g x]
      nth_rw 1 [← Quaternion.re_add_im (f x)]
      rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ (hq g), mul_one]
    show (f (g • x)).im = _
    rw [h2, Quaternion.im_add, Quaternion.im_coe, zero_add, eq_im h1]

end FurtherProofs.PropertyP
