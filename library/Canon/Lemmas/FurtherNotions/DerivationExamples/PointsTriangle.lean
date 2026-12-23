/-
Presheaves of points of trivial square-zero extensions.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints

/-!
# The square-zero triangle of an ordinary algebra and module

For a commutative algebra `A` and an `A`-module `M`, the triangle of animated algebras of the pair
`(A, M)` is, up to isomorphism, the chain `A ⟶ A ⊕ M ⟶ A` of ordinary algebras: its vertices are
the presheaves of points of the three algebras, and its edges are the zero section and the
projection.

## Main definitions and results

* `DerivedGeometry.PolynomialAlgebraCat.mapPoints`: the map of presheaves of points of a map of
  algebras.
* `DerivedGeometry.exists_iso_squareZeroTriangle`: the triangle of an ordinary pair.
-/

universe u

open CategoryTheory Simplicial Opposite
open TrivSqZeroExt (fstHom inlAlgHom)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of presheaves of points that a map of algebras gives by composition. -/
def PolynomialAlgebraCat.mapPoints {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) :
    (PolynomialAlgebraCat.points A : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      PolynomialAlgebraCat.points B where
  app R := ↾fun (φ : R.unop.Ring →ₐ[k] A) => f.comp φ
  naturality _ _ _ := rfl

variable (k) (A : Type u) [CommRing A] [Algebra k A] (M : Type u) [AddCommGroup M] [Module A M]
  [Module k M] [IsScalarTower k A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

open PolynomialAlgebraCat in
/-- The square-zero triangle of an ordinary pair `(A, M)` is the chain `A ⟶ A ⊕ M ⟶ A` of the zero
section and the projection of the trivial square-zero extension. -/
theorem exists_iso_squareZeroTriangle :
    ∃ C : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2,
      Nonempty (C ≅ ComposableArrows.mk₂ (mapPoints (inlAlgHom k A M))
        (mapPoints (fstHom k A M))) ∧
      (squareZeroTriangle k).app (op ⦋0⦌) (animatedModules.ofModule A M) =
        SSet.diagramVertex (SSet.yonedaEquiv.symm C ≫
          discretePresheaves (PolynomialAlgebraCat k)) := by
  let C : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2 :=
    SSet.yonedaEquiv (DerivationShape.extensionTriangle ≫
      shapeNerve (k := k) (0 : Derivation A A M))
  refine ⟨C, ⟨ComposableArrows.isoMk₂ PolynomialModuleCat.zeroModulePointsIso
    PolynomialModuleCat.differentialsPointsIso PolynomialModuleCat.zeroModulePointsIso ?_ ?_⟩, ?_⟩
  · refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact PolynomialModuleCat.differentialsPointsIso_inl R.unop x
  · refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (PolynomialModuleCat.differentialsPointsIso_fst R.unop x).symm
  · rw [← extensionTriangle_shapeDiagram (0 : Derivation A A M), Equiv.symm_apply_apply]
    exact congrArg SSet.diagramVertex (Category.assoc _ _ _).symm

end DerivedGeometry

end
