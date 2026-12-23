import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.PairSections
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.CoverDiagram
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.PushedPairs
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Classify

/-!
# The sections of the map of a line on `Pic × X`

A line on `Pic × X` is a map from `Pic` to the maps from `X` to a stack of lines.  Its sections over
a diagram of points of `X` are the values of the line at the inverse images of line bundles and
points.

## Main results

* `LanglandsStatement.isPointFamily_of_line`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack DerivedGeometry.DiagramValues InfinityCat
open InfinityCat.mappingFibration ClassicalLanglands SSet.ArrowRetraction

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {J : Type (u + 1)} [Category.{u} J] (D : J ⥤ (schemePrestack X).obj)
  {ρ : arrowTriples (schemePrestack X).toPrestack.obj.hom (𝟙 _) ⟶
    (schemePrestack X).toPrestack.obj.left}
  {hρ : ρ ≫ (schemePrestack X).toPrestack.obj.hom =
    arrowTriples.hom (schemePrestack X).toPrestack.obj.hom (𝟙 _)}

/-- **The sections of the map of a line** over a diagram of points are the values of the line. -/
theorem isPointFamily_of_line
    (hρc : constTriple (schemePrestack X).toPrestack.obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemePrestack X).toPrestack.obj.hom (𝟙 _))
    (M : StackLine ((picardPrestack X).prod (schemePrestack X)))
    (j : (linePrestack k).toPrestack ⟶ Z)
    {β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z}
    (hβ : AreNaturallyEquivalentOver Z.proj
      ((toPrestackProd (picardPrestack X) (schemePrestack X)).hom ≫ uncurry β.hom).left
      (M.classify j).hom.left) :
    IsPointFamily (picardPrestack X).p (D ⋙ (schemePrestack X).p)
      ((linePrestack k).toPrestackUnit ≫ j.hom) ρ hρ
      (diagramPointsMap D ≫ (schemePrestack X).toPrestackUnit)
      (pushedPairs D ⋙ M.toLines.toFunctor) ((picardPrestack X).toPrestackUnit ≫ β.hom) :=
  isPointFamily_of_pairs (pushedBundles_comp D) (pushedPoints_comp D) (toPushedBundles D)
    (toPushedPoints D) (fun _ => HEq.rfl) (fun _ => HEq.rfl) hρc M.toLines j hβ rfl

end LanglandsStatement

end
