import Canon.Lemmas.Links.Proofs.RepresentationTheory.Irrep
import Canon.Lemmas.MatrixRep.ClassicalShadow
import Canon.Other.Proofs.Algebra.ClassicalShadow

/-!
# Classical shadows in two versions

Let `A` be an algebra over an algebraically closed field. The library attaches to a class of
irreducible representations of `A` a point of the maximal spectrum of the centre of `A` in two ways:
`Canon.Irrep.classicalShadow` for classes of representations on `kⁿ`, and
`MatrixRep.Irrep.classicalShadow` for classes of representations by matrices. The two points agree.

## Main results

* `Published.Links.Irrep.classicalShadow_equiv`: corresponding classes have the same classical
  shadow.
-/

namespace Published.Links.Irrep

variable {k A : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]

/-- **Classical shadows agree.** The classical shadow `MatrixRep.Irrep.classicalShadow` of the class
of matrix representations that corresponds to a class `x` of representations on `kⁿ` is the
classical shadow `Canon.Irrep.classicalShadow` of `x`: both are the same point of the maximal
spectrum of the centre. -/
theorem classicalShadow_equiv (x : Canon.Irrep k A) :
    (equiv k A x).classicalShadow = x.classicalShadow := by
  rw [MatrixRep.Irrep.classicalShadow_eq_kerMaximal, centralCharacter_equiv]
  rfl

end Published.Links.Irrep
