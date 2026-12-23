import Canon.Skein.CharacterVariety.TraceRing

/-!
# The algebra of Brumfiel and Hilden of an abelian group

The algebra of Brumfiel and Hilden is the quotient of the group algebra in which the elements
`h + h⁻¹` are central. In the group algebra of an abelian group they are central already, so that
nothing is divided out.

## Main definition

* `Published3.Links.BrumfielHilden.groupAlgebraEquiv R A`: the isomorphism with the group algebra.
-/

open Skein

namespace Published3.Links.BrumfielHilden

variable (R A : Type*) [CommRing R] [CommGroup A]

/-- The homomorphism from the algebra of Brumfiel and Hilden of an abelian group `A` to the group
algebra that fixes the elements of `A`. -/
private noncomputable def toGroupAlgebra : BrumfielHilden R A →ₐ[R] MonoidAlgebra R A :=
  RingQuot.liftAlgHom R ⟨AlgHom.id R _, fun _ _ ⟨_, _, hx, hy⟩ => by rw [hx, hy, mul_comm]⟩

private theorem toGroupAlgebra_mk (a : MonoidAlgebra R A) :
    toGroupAlgebra R A (RingQuot.mkAlgHom R _ a) = a :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _

/-- **The algebra of Brumfiel and Hilden of an abelian group** `A` is the group algebra of `A`. -/
noncomputable def groupAlgebraEquiv : BrumfielHilden R A ≃ₐ[R] MonoidAlgebra R A :=
  AlgEquiv.ofAlgHom (toGroupAlgebra R A) (RingQuot.mkAlgHom R _)
    (AlgHom.ext (toGroupAlgebra_mk R A))
    (RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun a => congrArg _ (toGroupAlgebra_mk R A a)))

/-- The isomorphism with the group algebra fixes the elements of the group. -/
@[simp]
theorem groupAlgebraEquiv_of (a : A) :
    groupAlgebraEquiv R A (Skein.BrumfielHilden.of R A a) = MonoidAlgebra.of R A a :=
  toGroupAlgebra_mk R A _

end Published3.Links.BrumfielHilden
