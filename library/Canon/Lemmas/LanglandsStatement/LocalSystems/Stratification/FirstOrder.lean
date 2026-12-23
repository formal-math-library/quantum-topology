import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# First-order stratifications and connections

Over a curve with coordinate vector field `∂` the first neighbourhood of the diagonal is
`A[ε]`, with second projection `a ↦ a + ∂a ε`. An identification of the two pullbacks of an
`A`-algebra `B` that is the identity on the diagonal is then a homomorphism `B → B[ε]` over that
projection, and these correspond to the derivations of `B` extending `∂`: a connection on a torsor
is a lift of the vector field to its total space.

## Main results

* `Derivation.exists_algHom_dualNumber`: the homomorphism of a derivation.
* `Derivation.exists_of_algHom_dualNumber`: the derivation of a homomorphism.
-/

open TrivSqZeroExt

namespace Derivation

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] (D : Derivation k A A)

omit [Algebra A B] [Algebra k A] [CommRing A] in
/-- A derivation is the `ε`-part of a homomorphism to dual numbers lifting the identity. -/
theorem exists_algHom_dualNumber (E : Derivation k B B) :
    ∃ g : B →ₐ[k] DualNumber B, ∀ b, g b = inl b + inr (E b) := by
  refine ⟨{ toFun := fun b => inl b + inr (E b), map_one' := ?_, map_mul' := fun a b => ?_,
            map_zero' := ?_, map_add' := fun a b => ?_, commutes' := fun r => ?_ }, fun b => rfl⟩
  · ext <;> simp
  · ext <;> simp [mul_comm]
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp [algebraMap_eq_inl']

/-- A homomorphism to dual numbers lifting the identity over `a ↦ a + ∂a ε` is given by exactly
one derivation extending `∂`. -/
theorem exists_of_algHom_dualNumber (g : B →ₐ[k] DualNumber B) (hfst : ∀ b, fst (g b) = b)
    (hg : ∀ a, g (algebraMap A B a) =
      inl (algebraMap A B a) + inr (algebraMap A B (D a))) :
    ∃! E : Derivation k B B, (∀ b, g b = inl b + inr (E b)) ∧
      ∀ a, E (algebraMap A B a) = algebraMap A B (D a) := by
  have key : ∀ b, g b = inl b + inr (snd (g b)) := fun b => by ext <;> simp [hfst]
  let l : B →ₗ[k] B :=
    { toFun := fun b => snd (g b)
      map_add' := fun a b => by simp
      map_smul' := fun r b => by simp }
  refine ⟨Derivation.mk' l fun a b => ?_, ⟨key, fun a => ?_⟩, fun E' hE' => ?_⟩
  · simp [l, hfst, mul_comm]
  · simpa [l, Algebra.algebraMap_eq_smul_one] using congrArg snd (hg a)
  · ext b
    simpa [l] using (congrArg snd (hE'.1 b)).symm

end Derivation
