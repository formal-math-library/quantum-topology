import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Affine spaces as prestacks, with their identity points

The prestack of points of affine `n`-space, in the form of the algebra under the de Rham points of
the polynomial dg algebra, and the point of its de Rham prestack given by the identity.

## Main definitions

* `DerivedGeometry.affineSpacePrestack`, `DerivedGeometry.affineSpaceChart`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- The polynomial algebra as an object of dg algebras. -/
abbrev affineSpaceAlgebra : (DGAlgebra k) _⦋0⦌ := algebraVertex (polynomialDGAlgebra k n)

/-- The algebra under the de Rham points of the polynomial algebra. -/
abbrev affineSpaceRing : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _
    ((toAnimated k).app _ (affineSpaceAlgebra k n))).obj 0

/-- It is the polynomial algebra. -/
def affineSpaceRingEquiv : affineSpaceRing k n ≃ₐ[k] MvPolynomial (Fin n) k :=
  let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)
  (reducedPiZeroEquiv (affineSpaceAlgebra k n)).symm.trans ((nilradicalQuotientEquiv e).trans
    ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero (MvPolynomial (Fin n) k))).trans
      (AlgEquiv.quotientBot k _)))

/-- The prestack of points of affine space. -/
def affineSpacePrestack : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor (coyoneda.obj (op (affineSpaceRing k n)))

/-- The identity point of affine space. -/
def affineSpacePoint : (affineSpacePrestack k n).obj :=
  ⟨affineSpaceRing k n, 𝟙 _⟩

/-- The identity point, as a point of the de Rham prestack over the polynomial algebra. -/
def affineSpaceChart :
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (affineSpacePoint k n),
        (toAnimated k).app _ (affineSpaceAlgebra k n)), ComposableArrows.ext₀ rfl⟩,
      affineSpaceAlgebra k n), rfl⟩

/-- A rational point of affine space. -/
def affineSpaceRationalPoint (v : Fin n → k) : (affineSpacePrestack k n).obj :=
  ⟨CommAlgCat.of k k, CommAlgCat.ofHom
    ((MvPolynomial.aeval v).comp (affineSpaceRingEquiv k n).toAlgHom)⟩

end DerivedGeometry

end
