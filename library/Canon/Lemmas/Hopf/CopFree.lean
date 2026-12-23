/-
The antipode of a Hopf algebra that is finite and free over a commutative ring is bijective, and
the co-opposite of such a Hopf algebra is a Hopf algebra.
-/
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.LarsonSweedler
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The co-opposite of a finite free Hopf algebra over a commutative ring

Let `A` be a Hopf algebra that is finite and free as a module over a commutative ring `R`.

* `Hopf.antipode_bijective_of_free`: the antipode of `A` is bijective. Over a field this is
  `Hopf.antipode_bijective`; in general the determinant of the antipode lies in no maximal ideal,
  because the base change of `A` to each residue field is a finite-dimensional Hopf algebra.
* `Hopf.antipodeInvOfFree`: the inverse of the antipode, as a linear map.
* `Hopf.Cop.instHopfAlgebraOfFree`: the co-opposite `Hopf.Cop R A`, with the coproduct of `A`
  followed by the swap of the two factors, is a Hopf algebra; its antipode is the inverse of the
  antipode of `A`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section Bijective

variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A] [Module.Free R A]
  [Module.Finite R A]

/-- The determinant of the antipode of a Hopf algebra that is finite and free over a commutative
ring is a unit: it lies in no maximal ideal, because over the residue field the base change of
the antipode is the antipode of a finite-dimensional Hopf algebra, which is bijective. -/
theorem isUnit_det_antipode : IsUnit (LinearMap.det (antipode R (A := A))) := by
  by_contra h
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hbij := antipode_bijective (R ⧸ m) ((R ⧸ m) ⊗[R] A)
  have hS : antipode (R ⧸ m) (A := (R ⧸ m) ⊗[R] A) =
      (antipode R (A := A)).baseChange (R ⧸ m) := by
    rw [TensorProduct.antipode_def]
    rfl
  have hdet : LinearMap.det (antipode (R ⧸ m) (A := (R ⧸ m) ⊗[R] A)) = 0 := by
    rw [hS, LinearMap.det_baseChange]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  have hunit := (LinearEquiv.ofBijective _ hbij).isUnit_det'
  have hcoe : ((LinearEquiv.ofBijective _ hbij :
      (R ⧸ m) ⊗[R] A ≃ₗ[R ⧸ m] (R ⧸ m) ⊗[R] A) : (R ⧸ m) ⊗[R] A →ₗ[R ⧸ m] (R ⧸ m) ⊗[R] A) =
      antipode (R ⧸ m) (A := (R ⧸ m) ⊗[R] A) := LinearMap.ext fun _ => rfl
  rw [hcoe, hdet] at hunit
  exact not_isUnit_zero hunit

/-- The antipode of a Hopf algebra that is finite and free over a commutative ring is
bijective. -/
theorem antipode_bijective_of_free : Function.Bijective (antipode R : A → A) := by
  have h := (LinearMap.isUnit_iff_isUnit_det (antipode R (A := A))).2 (isUnit_det_antipode R A)
  exact (Module.End.isUnit_iff _).1 h

/-- The inverse of the antipode of a Hopf algebra that is finite and free over a commutative
ring, as a linear map. -/
def antipodeInvOfFree : A →ₗ[R] A :=
  (LinearEquiv.ofBijective (antipode R (A := A)) (antipode_bijective_of_free R A)).symm

/-- The inverse of the antipode after the antipode is the identity. -/
theorem antipodeInvOfFree_antipode (x : A) : antipodeInvOfFree R A (antipode R x) = x :=
  (LinearEquiv.ofBijective (antipode R (A := A)) (antipode_bijective_of_free R A)).symm_apply_apply
    x

/-- The antipode after its inverse is the identity. -/
theorem antipode_antipodeInvOfFree (x : A) : antipode R (antipodeInvOfFree R A x) = x :=
  (LinearEquiv.ofBijective (antipode R (A := A)) (antipode_bijective_of_free R A)).apply_symm_apply
    x

end Bijective

namespace Cop

section Module

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The co-opposite `Hopf.Cop R A` of an algebra `A` which is free as a module over `R` is free as a
module. -/
instance instFree [Module.Free R A] : Module.Free R (Cop R A) :=
  inferInstanceAs (Module.Free R A)

/-- The co-opposite `Hopf.Cop R A` of an algebra `A` which is finite as a module over `R` is finite
as a module. -/
instance instFinite [Module.Finite R A] : Module.Finite R (Cop R A) :=
  inferInstanceAs (Module.Finite R A)

end Module

variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A] [Module.Free R A]
  [Module.Finite R A]

/-- The co-opposite of a Hopf algebra that is finite and free over a commutative ring is a Hopf
algebra: its antipode is the inverse of the antipode. Over a field this is the structure of
`Hopf.Cop.instHopfAlgebra`, which has priority. -/
instance (priority := low) instHopfAlgebraOfFree : HopfAlgebra R (Cop R A) where
  antipode := antipodeInvOfFree R A
  mul_antipode_rTensor_comul := LinearMap.ext fun a : A => by
    have h := sum_antipodeInv_mul (antipodeInvOfFree_antipode R A)
      (antipode_antipodeInvOfFree R A) (ℛ R a).index (ℛ R a).left (ℛ R a).right
      (ℛ R a).eq
    change LinearMap.mul' R A ((antipodeInvOfFree R A).rTensor A
      (TensorProduct.comm R A A (comul (R := R) (A := A) a))) =
        algebraMap R A (counit (R := R) (A := A) a)
    rw [← (ℛ R a).eq, ← h]
    simp
  mul_antipode_lTensor_comul := LinearMap.ext fun a : A => by
    have h := sum_mul_antipodeInv (antipodeInvOfFree_antipode R A)
      (antipode_antipodeInvOfFree R A) (ℛ R a).index (ℛ R a).left (ℛ R a).right
      (ℛ R a).eq
    change LinearMap.mul' R A ((antipodeInvOfFree R A).lTensor A
      (TensorProduct.comm R A A (comul (R := R) (A := A) a))) =
        algebraMap R A (counit (R := R) (A := A) a)
    rw [← (ℛ R a).eq, ← h]
    simp

/-- The antipode of the co-opposite of a finite free Hopf algebra undoes the antipode of the
Hopf algebra. -/
theorem antipode_antipode_of_free (a : A) :
    antipode R (A := Cop R A) (antipode R (A := A) a) = a :=
  antipodeInvOfFree_antipode R A a

/-- The antipode of a finite free Hopf algebra undoes the antipode of its co-opposite. -/
theorem antipode_antipode_of_free' (a : Cop R A) :
    antipode R (A := A) (antipode R (A := Cop R A) a) = a :=
  antipode_antipodeInvOfFree R A a

end Cop

end Hopf
