/-
Polynomial maps of the affine line.
-/
import Canon.DerivedGeometry.AffineLinePrestack
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial maps of the affine line

The point `X` over `k[X]` is the initial point of the affine line, and a polynomial gives a map
of the affine line to itself.

## Main definitions

* `NonClassicalClause.initialPoint`, `NonClassicalClause.evaluationHom`
* `NonClassicalClause.polynomialMap`
-/

universe u

open CategoryTheory DerivedGeometry Polynomial

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable (k : Type u) [CommRing k]

/-- The polynomial algebra in one variable. -/
abbrev polynomialAlgebra : CommAlgCat.{u} k :=
  CommAlgCat.of k k[X]

/-- The coordinate, the initial point of the affine line. -/
abbrev initialPoint : (ClassicalPrestack.affineLine k).obj :=
  ClassicalPrestack.affineLine.point k (polynomialAlgebra k) X

variable {k}

/-- Evaluation at an element, as a map of algebras. -/
def evaluationHom {R : CommAlgCat.{u} k} (r : R) : polynomialAlgebra k ⟶ R :=
  CommAlgCat.ofHom (aeval r)

theorem evaluationHom_apply {R : CommAlgCat.{u} k} (r : R) (p : k[X]) :
    (evaluationHom r).hom p = aeval r p :=
  rfl

theorem evaluationHom_X :
    evaluationHom (R := polynomialAlgebra k) X = 𝟙 (polynomialAlgebra k) :=
  CommAlgCat.hom_ext (Polynomial.algHom_ext (aeval_X _))

theorem evaluationHom_comp {R S : CommAlgCat.{u} k} (r : R) (f : R ⟶ S) :
    evaluationHom r ≫ f = evaluationHom (f.hom r) :=
  CommAlgCat.hom_ext (Polynomial.algHom_ext ((congrArg f.hom (aeval_X r)).trans (aeval_X _).symm))

/-- The morphism from the initial point to a point. -/
def fromInitialPoint (a : (ClassicalPrestack.affineLine k).obj) : initialPoint k ⟶ a :=
  CategoryOfElements.homMk (initialPoint k) a (evaluationHom (R := a.1) a.2) (aeval_X (R := k) _)

/-- The map of the affine line to itself of a polynomial. -/
def polynomialMap (p : k[X]) :
    (ClassicalPrestack.affineLine k).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory where
  obj a := ⟨a.1, aeval (R := k) (A := a.1) a.2 p⟩
  map {a b} f := ⟨f.val, by
    change f.val.hom (aeval (R := k) (A := a.1) a.2 p) = aeval (R := k) (A := b.1) b.2 p
    exact (aeval_algHom_apply f.val.hom a.2 p).symm.trans (congrArg
      (fun y => aeval (R := k) (A := b.1) y p) f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The value of a polynomial map at the initial point. -/
theorem polynomialMap_initialPoint (p : k[X]) :
    (polynomialMap p).obj (initialPoint k) =
      ClassicalPrestack.affineLine.point k (polynomialAlgebra k) p :=
  congrArg (ClassicalPrestack.affineLine.point k (polynomialAlgebra k)) (aeval_X_left_apply p)

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
