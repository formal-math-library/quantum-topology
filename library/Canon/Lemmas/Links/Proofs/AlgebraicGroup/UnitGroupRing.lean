import Canon.Lemmas.RingTheory.UnitGroupRing
import Canon.Published.AlgebraicGroup.UnitGroupRing

/-!
# The coordinate ring of the group of units of an algebra

Let `M` be an algebra over a field with a finite basis. The coordinate ring of its group of units is
the polynomial ring in the coordinates with the norm form inverted. The norm form is taken as the
determinant of a matrix of linear forms for `OpenOrbit.UnitRing`, and as the norm of the generic
element for `Published.AlgebraicGroup.UnitGroupRing`. Both give the same polynomial, so that the two
rings are isomorphic over the polynomial ring.

## Main definitions and results

* `Published.Links.UnitGroupRing.normForm_eq`: the two norm forms are equal.
* `Published.Links.UnitGroupRing.equiv`: the isomorphism of the two coordinate rings.
-/

open scoped TensorProduct
open MvPolynomial

namespace Published.Links.UnitGroupRing

variable {k : Type*} [Field k] {M : Type*} [Ring M] [Algebra k M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι k M)

/-- The norm form `OpenOrbit.normForm` of an algebra in a basis, the determinant of the matrix of
the left multiplication by the generic element, is the norm form
`Published.AlgebraicGroup.normForm`. -/
theorem normForm_eq : OpenOrbit.normForm b = AlgebraicGroup.normForm b := by
  rw [AlgebraicGroup.normForm, Algebra.norm_eq_matrix_det (b.baseChange (MvPolynomial ι k)),
    OpenOrbit.normForm]
  congr 1
  ext1 l j
  rw [Algebra.leftMulMatrix_eq_repr_mul, OpenOrbit.genericMulLeft]
  simp [Finset.sum_mul, smul_eq_C_mul]

/-- The coordinate rings `OpenOrbit.UnitRing` and `Published.AlgebraicGroup.UnitGroupRing` of the
group of units of an algebra are isomorphic as algebras over the polynomial ring in the
coordinates. -/
noncomputable def equiv :
    OpenOrbit.UnitRing b ≃ₐ[MvPolynomial ι k] AlgebraicGroup.UnitGroupRing b :=
  have : IsLocalization.Away (OpenOrbit.normForm b) (AlgebraicGroup.UnitGroupRing b) :=
    normForm_eq b ▸ inferInstance
  IsLocalization.algEquiv (Submonoid.powers (OpenOrbit.normForm b)) _ _

end Published.Links.UnitGroupRing
