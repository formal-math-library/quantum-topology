import Canon.StateSum.Spherical
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Two isomorphic objects with different traces

An example for trace pairings: a linear category with two isomorphic objects, on which the trace of the
identity is one and two.
-/

namespace Published2.TracePairing

open CategoryTheory StateSum

/-- The two objects of a category in which the morphisms are the rational numbers. -/
inductive TwoObjects
  /-- The object with trace one. -/
  | one
  /-- The object with trace two. -/
  | two

namespace TwoObjects

instance : Category TwoObjects where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f * g : ℚ)
  id_comp := one_mul (M := ℚ)
  comp_id := mul_one (M := ℚ)
  assoc := mul_assoc (G := ℚ)

instance : Preadditive TwoObjects where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ := add_mul (R := ℚ)
  comp_add _ _ _ := mul_add (R := ℚ)

instance : Linear ℚ TwoObjects where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := smul_mul_assoc (α := ℚ) (β := ℚ) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (α := ℚ) (β := ℚ) r f g

/-- The trace of a number, an endomorphism of one of the two objects. -/
def tr : ∀ X : TwoObjects, (X ⟶ X) →ₗ[ℚ] ℚ
  | one => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  | two => (2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)

/-- The pairing of two numbers is their product, times the trace of the identity of the source. -/
theorem tracePairing_apply (X Y : TwoObjects) (f g : ℚ) :
    tracePairing tr X Y f g = tr X (𝟙 X) * (f * g) := by
  cases X
  · exact (one_mul (f * g)).symm
  · exact congrArg (· * (f * g)) (mul_one (2 : ℚ)).symm

/-- The trace of the identity is not zero. -/
theorem tr_id_ne_zero : ∀ X : TwoObjects, tr X (𝟙 X) ≠ 0
  | one => one_ne_zero (α := ℚ)
  | two => two_ne_zero (α := ℚ) ∘ (mul_one (2 : ℚ)).symm.trans

instance (X Y : TwoObjects) : (tracePairing tr X Y).IsPerfPair := by
  have : Module.Finite ℚ (X ⟶ Y) := inferInstanceAs (Module.Finite ℚ ℚ)
  refine .of_injective ((injective_iff_map_eq_zero _).2 fun (f : ℚ) hf => ?_)
    ((injective_iff_map_eq_zero _).2 fun (g : ℚ) hg => ?_)
  · have h := (tracePairing_apply X Y f 1).symm.trans (LinearMap.congr_fun hf (1 : ℚ))
    simpa [tr_id_ne_zero X] using h
  · have h := (tracePairing_apply X Y 1 g).symm.trans (LinearMap.congr_fun hg (1 : ℚ))
    simpa [tr_id_ne_zero X] using h

end TwoObjects

end Published2.TracePairing
