/-
The commutator of two first-order points in a convolution ring.
-/
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# The commutator of two first-order points

In the convolution ring of linear forms on a bialgebra with values in a commutative algebra the
forms `1 + a F` and `1 + b G`, for `a` and `b` of square zero, commute up to
`1 + a b (F G - G F)`.

## Main results

* `ClassicalLanglands.FurtherTheory.one_add_mul_one_add`
-/

noncomputable section

open TensorProduct WithConv

namespace ClassicalLanglands.FurtherTheory

variable {k : Type*} [CommRing k] {C : Type*} [CommRing C] [Bialgebra k C]
  {R : Type*} [CommRing R] [Algebra k R]

/-- The form `x ↦ a F(x)`. -/
def scale (a : R) (F : WithConv (C →ₗ[k] R)) : WithConv (C →ₗ[k] R) :=
  toConv (LinearMap.mulLeft k a ∘ₗ F.ofConv)

/-- Scaling respects differences of forms. -/
theorem scale_sub (a : R) (F G : WithConv (C →ₗ[k] R)) : scale a (F - G) = scale a F - scale a G :=
  ofConv_injective (LinearMap.ext fun x ↦ by simp [scale, mul_sub])

/-- Scaling by zero. -/
theorem scale_zero (F : WithConv (C →ₗ[k] R)) : scale 0 F = 0 :=
  ofConv_injective (LinearMap.ext fun x ↦ by simp [scale])

/-- A product of scaled forms is the scaled product. -/
theorem scale_mul_scale (a b : R) (F G : WithConv (C →ₗ[k] R)) :
    scale a F * scale b G = scale (a * b) (F * G) := by
  refine ofConv_injective (LinearMap.ext fun x ↦ ?_)
  simp only [scale, LinearMap.convMul_apply, ofConv_toConv, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  induction Coalgebra.comul (R := k) x with
  | zero => simp
  | tmul y y' => simp; ring
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']

/-- Two first-order points commute up to the second-order point of the commutator. -/
theorem one_add_mul_one_add {a b : R} (ha : a * a = 0) (hb : b * b = 0)
    (F G : WithConv (C →ₗ[k] R)) :
    (1 + scale a F) * (1 + scale b G) =
      (1 + scale (a * b) (F * G - G * F)) * (1 + scale b G) * (1 + scale a F) := by
  have hz : ∀ (e : R) (V : WithConv (C →ₗ[k] R)), e = 0 → scale e V = 0 :=
    fun e V h ↦ by rw [h, scale_zero]
  have h₁ : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have h₂ : a * b * a = 0 := by rw [mul_right_comm, ha, zero_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, scale_mul_scale, scale_sub, sub_mul,
    mul_comm b a, hz _ _ h₁, hz _ _ h₂, zero_mul]
  abel

end ClassicalLanglands.FurtherTheory

end
