/-
The antipode of a commutative or cocommutative Hopf algebra is an involution.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The antipode of a commutative or cocommutative Hopf algebra

For a Hopf algebra `A` over a commutative semiring `R`, with antipode `S`:

* `Hopf.antipode_antipode_of_sum_antipode_mul`: if `∑ S(a₂) a₁ = ε(a) 1` for all `a` then
  `S (S a) = a`. Indeed `S ∘ S` is then a right inverse of `S` for the convolution product of
  linear endomorphisms, while the identity is a left inverse.
* `Hopf.antipode_antipode_of_comm`, `Hopf.antipode_antipode_of_cocomm`: `S (S a) = a` when `A`
  is commutative, respectively cocommutative.

Everything here is stated in Mathlib's vocabulary.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- If `∑ S(a₂) a₁ = ε(a) 1` for all `a`, then the antipode is an involution. -/
theorem antipode_antipode_of_sum_antipode_mul
    (h : ∀ a : A, ∑ i ∈ (ℛ R a).index, antipode R ((ℛ R a).right i) * (ℛ R a).left i =
      algebraMap R A (counit a)) (a : A) :
    antipode R (antipode R a) = a := by
  have h1 : toConv (antipode R (A := A)) * toConv (antipode R ∘ₗ antipode R) = 1 := by
    ext c
    rw [(ℛ R c).convMul_apply, LinearMap.convOne_apply]
    simp only [LinearMap.comp_apply]
    simp only [← antipode_mul_antidistrib, ← map_sum, h c]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
  have h2 := left_inv_eq_right_inv LinearMap.id_mul_antipode h1
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv h2) a).symm

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_comm {A : Type*} [CommSemiring A] [HopfAlgebra R A] (a : A) :
    antipode R (antipode R a) = a := by
  refine antipode_antipode_of_sum_antipode_mul (fun c => ?_) a
  simp only [mul_comm (antipode R _)]
  exact sum_mul_antipode_eq_algebraMap_counit (ℛ R c)

/-- The antipode of a cocommutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_cocomm [IsCocomm R A] (a : A) :
    antipode R (antipode R a) = a := by
  refine antipode_antipode_of_sum_antipode_mul (fun c => ?_) a
  have h := mul_antipode_rTensor_comul_apply (R := R) c
  rw [← comm_comul R c, ← (ℛ R c).eq] at h
  simpa using h

end Hopf
