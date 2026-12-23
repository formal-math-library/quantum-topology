/-
Linear forms and characters on tensor squares and cubes, and sign characters of group
algebras: tools to tell explicit tensors apart.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# Evaluating tensors on linear forms and characters

For linear forms `f`, `f'`, `f''` on a module `M` over a commutative ring `k`:

* `Hopf.tensorForm f f'` is the linear form `a ⊗ b ↦ f a * f' b` on `M ⊗ M`;
* `Hopf.tensorForm₃ f f' f''` is the linear form `(a ⊗ b) ⊗ c ↦ f a * f' b * f'' c` on
  `(M ⊗ M) ⊗ M`.

For characters `φ`, `ψ`, `χ` of a `k`-algebra `A` (algebra maps to `k`), `Hopf.tensorChar φ ψ`
and `Hopf.tensorChar₃ φ ψ χ` are the same maps, now as characters of `A ⊗ A` and of
`(A ⊗ A) ⊗ A`. Two tensors that take different values under such a map are different.

For a group `G` with a homomorphism `π` to `ℤˣ = {1, -1}`, `Hopf.signChar k π` is the
character of the group algebra `k[G]` that sends a group element `m` to the sign `π m`.
-/

open TensorProduct

namespace Hopf

section Forms

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]

/-- The linear form `a ⊗ b ↦ f a * f' b` on `M ⊗ M`. -/
def tensorForm (f f' : M →ₗ[k] k) : M ⊗[k] M →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map f f'

/-- The linear form `(a ⊗ b) ⊗ c ↦ f a * f' b * f'' c` on `(M ⊗ M) ⊗ M`. -/
def tensorForm₃ (f f' f'' : M →ₗ[k] k) : (M ⊗[k] M) ⊗[k] M →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (tensorForm f f') f''

/-- `tensorForm` on a pure tensor. -/
@[simp] theorem tensorForm_tmul (f f' : M →ₗ[k] k) (a b : M) :
    tensorForm f f' (a ⊗ₜ[k] b) = f a * f' b := by
  simp [tensorForm]

/-- `tensorForm₃` on a tensor whose first factor is any two-tensor. -/
@[simp] theorem tensorForm₃_tmul (f f' f'' : M →ₗ[k] k) (x : M ⊗[k] M) (c : M) :
    tensorForm₃ f f' f'' (x ⊗ₜ[k] c) = tensorForm f f' x * f'' c := by
  simp [tensorForm₃]

end Forms

section Characters

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- The character `a ⊗ b ↦ φ a * ψ b` of `A ⊗ A` attached to two characters of `A`. -/
def tensorChar (φ ψ : A →ₐ[k] k) : A ⊗[k] A →ₐ[k] k :=
  (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map φ ψ)

/-- The character `(a ⊗ b) ⊗ c ↦ φ a * ψ b * χ c` of `(A ⊗ A) ⊗ A` attached to three
characters of `A`. -/
def tensorChar₃ (φ ψ χ : A →ₐ[k] k) : (A ⊗[k] A) ⊗[k] A →ₐ[k] k :=
  (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map (tensorChar φ ψ) χ)

/-- `tensorChar` on a pure tensor. -/
@[simp] theorem tensorChar_tmul (φ ψ : A →ₐ[k] k) (a b : A) :
    tensorChar φ ψ (a ⊗ₜ[k] b) = φ a * ψ b := by
  simp [tensorChar]

/-- `tensorChar₃` on a tensor whose first factor is any two-tensor. -/
@[simp] theorem tensorChar₃_tmul (φ ψ χ : A →ₐ[k] k) (x : A ⊗[k] A) (c : A) :
    tensorChar₃ φ ψ χ (x ⊗ₜ[k] c) = tensorChar φ ψ x * χ c := by
  simp [tensorChar₃]

end Characters

section Sign

variable (k : Type*) [CommRing k] {G : Type*} [Monoid G]

/-- The sign character of a group algebra attached to a homomorphism `π : G →* ℤˣ`: the
algebra map `k[G] → k` sending a group element `m` to the sign `π m`, read in `k`. -/
noncomputable def signChar (π : G →* ℤˣ) : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G
    ((Units.coeHom k).comp ((Units.map (Int.castRingHom k).toMonoidHom).comp π))

/-- The sign character on a group element. -/
@[simp] theorem signChar_of (π : G →* ℤˣ) (m : G) :
    signChar k π (MonoidAlgebra.of k G m) = ((π m : ℤ) : k) := by
  simp [signChar]

end Sign

end Hopf
