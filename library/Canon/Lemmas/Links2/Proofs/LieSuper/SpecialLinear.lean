import Canon.Lemmas.LieSuper.Ladder.GlModel
import Canon.Published2.LieSuper.SpecialLinear

/-!
# The matrices of supertrace zero in the two parts of the library

The proofs work over a field, the official notions over every commutative ring.  Over a field the
special linear Lie superalgebra, the action of all matrices on it and the odd components of its
elements are the same.

## Main results

* `Published2.Links.SpecialLinear.kerStr_eq`: the matrices of supertrace zero.
* `Published2.Links.SpecialLinear.adS_eq`: the action of all matrices by the supercommutator.
* `Published2.Links.SpecialLinear.oddS_eq`: the odd component.
-/

namespace Published2.Links.SpecialLinear

open LieSuper.GlTensor Published2.LieSuper

variable {K : Type*} [Field K] {I : Type*} [Fintype I] (p : I → ZMod 2)

/-- The matrices of supertrace zero are the official special linear Lie superalgebra. -/
theorem kerStr_eq : kerStr K p = specialLinear K p := rfl

variable [DecidableEq I]

/-- The supercommutator with a matrix is the official adjoint action on the matrices of supertrace
zero. -/
theorem adS_eq : adS (K := K) p = specialLinearAdjoint p := rfl

/-- The component of a degree is the projection to the part of this degree. -/
theorem parityComponent_eq_proj (i : ZMod 2) (X : Matrix I I K) :
    LieSuperalgebraB.parityComponent p i X = GradedAlgebra.proj (Matrix.parityPart p) i X := by
  have h := fun j => LieSuper.proj_of_mem (LieSuperalgebraB.parityComponent_mem p j X) i
  conv_rhs => rw [← LieSuperalgebraB.parityComponent_zero_add_one p X, map_add, h, h]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;> simp

/-- The odd component of a matrix of supertrace zero is the official one. -/
theorem oddS_eq (x : kerStr K p) : oddS p x = specialLinearComponent p 1 x :=
  Subtype.ext (parityComponent_eq_proj p 1 (x : Matrix I I K))

end Published2.Links.SpecialLinear
