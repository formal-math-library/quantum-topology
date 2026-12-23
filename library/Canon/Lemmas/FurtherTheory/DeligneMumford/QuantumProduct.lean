/-
The quantum product of a cohomological field theory.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.UnitalCohFT
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FrobeniusAlgebra

/-!
# The quantum product

The product of a cohomological field theory with flat unit makes its space of vectors a
commutative Frobenius algebra.  It is associative because the space of four-pointed spheres is
connected, so that its boundary points all give the same number.

## Main results

* `FurtherTheory.FlatCohFT.mul_comm`, `mul_one`, `mul_assoc`.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

open StableNodalCurve (Moduli)
open DeligneMumford

namespace FlatCohFT

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {one : V} (F : FlatCohFT η one)

/-- The three-point classes are the numbers `η(u · w, x)`. -/
theorem omega_three_eq (u w x : V) : F.omega 0 3 ![u, w, x] = η (F.mul u w) x • 1 :=
  toUnital_mul F u w ▸ CohFT.omega_three_eq isDeligneMumford_data F.toUnital u w x

/-- The flat unit is a unit for the product. -/
theorem mul_one (u : V) : F.mul u one = u :=
  toUnital_mul F u one ▸ CohFT.mul_unit isDeligneMumford_data F.toUnital u

/-- The product is commutative. -/
theorem mul_comm (u w : V) : F.mul u w = F.mul w u :=
  toUnital_mul F u w ▸ toUnital_mul F w u ▸ CohFT.mul_comm' isDeligneMumford_data F.toUnital u w

/-- The number `η(u · w, x)` is symmetric. -/
theorem pairing_mul_right_comm (u w x : V) : η (F.mul u w) x = η (F.mul u x) w :=
  toUnital_mul F u w ▸ toUnital_mul F u x ▸
    CohFT.pairing_mul_right_comm isDeligneMumford_data F.toUnital u w x

/-- **The four-point number at any point of `M̄_{0,4}`.** -/
theorem valueAt_omega_four (p : Moduli 0 4) (u v w x : V) :
    ComplexCohomology.valueAt p (F.omega 0 4 ![u, v, w, x]) = η (F.mul u v) (F.mul w x) :=
  toUnital_mul F u v ▸ toUnital_mul F w x ▸
    CohFT.valueAt_omega_four isDeligneMumford_data F.toUnital p u v w x

/-- **The product is associative.** -/
theorem mul_assoc (u v w : V) : F.mul (F.mul u v) w = F.mul u (F.mul v w) := by
  simp only [← toUnital_mul]
  exact CohFT.mul_assoc isDeligneMumford_data F.toUnital u v w

end FlatCohFT

end FurtherTheory
