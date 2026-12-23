/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The commutative algebra of a bilinear product

An associative and commutative bilinear product with a unit makes a module a commutative algebra.
Here the module is the free one on a set `Θ`.

## Main statements

* `FurtherTheorems.ThetaBases.exists_algebra_basis`.
-/

namespace FurtherTheorems.ThetaBases

universe u v

variable {k : Type u} {Θ : Type v} [CommRing k]

/-- An associative and commutative bilinear product with the unit `e` on a free module is the
product of a commutative algebra in a basis. -/
theorem exists_algebra_basis (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)) (e : Θ →₀ k)
    (hassoc : ∀ u v w, mul (mul u v) w = mul u (mul v w)) (hcomm : ∀ u v, mul u v = mul v u)
    (hone : ∀ u, mul e u = u) :
    ∃ (M : Type (max v u)) (_ : CommRing M) (_ : Algebra k M) (θ : Module.Basis Θ k M),
      θ.repr 1 = e ∧ ∀ u v, θ.repr (θ.repr.symm u * θ.repr.symm v) = mul u v := by
  let _ : CommRing (Θ →₀ k) :=
    { (inferInstance : AddCommGroup (Θ →₀ k)) with
      mul := fun u v => mul u v
      one := e
      left_distrib := fun u v w => map_add (mul u) v w
      right_distrib := fun u v w => LinearMap.map_add₂ mul u v w
      zero_mul := fun u => LinearMap.map_zero₂ mul u
      mul_zero := fun u => map_zero (mul u)
      mul_assoc := hassoc
      one_mul := hone
      mul_one := fun u => (hcomm u _).trans (hone u)
      mul_comm := hcomm }
  let _ : Algebra k (Θ →₀ k) := Algebra.ofModule (fun r u v => LinearMap.map_smul₂ mul r u v)
    fun r u v => map_smul (mul u) r v
  exact ⟨Θ →₀ k, inferInstance, inferInstance, .ofRepr (LinearEquiv.refl k _), rfl, fun _ _ => rfl⟩

end FurtherTheorems.ThetaBases
