/-
Eichler transvections move a characteristic vector of square one to the standard one.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Eichler transvections and characteristic vectors

The Eichler transvections of an integral symmetric form along an isotropic vector `u`, by a
vector `x` orthogonal to it, are isometries.

## Main results

* `HandleCalculus.eichler`: the transvection `E(u, x)`, an isometry.
-/

namespace HandleCalculus

variable {V : Type*} [AddCommGroup V]

/-- The linear map underlying the Eichler transvection of the isotropic vector `u`, the vector
`x` and the half square `k` of `x`. -/
def eichlerMap (B : LinearMap.BilinForm ℤ V) (u x : V) (k : ℤ) : V →ₗ[ℤ] V :=
  LinearMap.id + (B.flip u).smulRight x - (B.flip x).smulRight u -
    k • (B.flip u).smulRight u

/-- The value of a transvection. -/
theorem eichlerMap_apply (B : LinearMap.BilinForm ℤ V) (u x : V) (k : ℤ) (y : V) :
    eichlerMap B u x k y = y + B y u • x - B y x • u - (k * B y u) • u := by
  simp [eichlerMap, mul_smul, smul_comm k]

/-- The transvection of `-x` undoes that of `x`. -/
theorem eichlerMap_neg {B : LinearMap.BilinForm ℤ V} {u x : V} {k : ℤ}
    (hu : B u u = 0) (hxu : B x u = 0) (hux : B u x = 0) (hx : B x x = 2 * k) (y : V) :
    eichlerMap B u (-x) k (eichlerMap B u x k y) = y := by
  rw [eichlerMap_apply, eichlerMap_apply]
  simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hxu, hux, hx, smul_neg, mul_zero, sub_zero, add_zero,
    neg_smul]
  module

/-- **The Eichler transvection** `y ↦ y + (y, u) x - (y, x) u - k (y, u) u`, for `u` isotropic,
`x` orthogonal to it and of square `2 k`. -/
def eichler (B : LinearMap.BilinForm ℤ V) (hB : B.IsSymm) {u x : V} {k : ℤ} (hu : B u u = 0)
    (hxu : B x u = 0) (hx : B x x = 2 * k) : V ≃ₗ[ℤ] V :=
  LinearEquiv.ofLinearMap (eichlerMap B u x k) (eichlerMap B u (-x) k)
    (LinearMap.ext fun y => by
      simpa using eichlerMap_neg (x := -x) hu (by simp [hxu])
        (by simp [hB.eq u x, hxu]) (by simpa using hx) y)
    (LinearMap.ext fun y => eichlerMap_neg hu hxu (by simp [hB.eq u x, hxu]) hx y)

variable {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) {u x : V} {k : ℤ} (hu : B u u = 0)
  (hxu : B x u = 0) (hx : B x x = 2 * k)

/-- The value of the transvection. -/
@[simp] theorem eichler_apply (y : V) :
    eichler B hB hu hxu hx y = y + B y u • x - B y x • u - (k * B y u) • u :=
  eichlerMap_apply B u x k y

end HandleCalculus
