import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.FunctorDeRham

/-!
# The de Rham prestack of a functor with one value

A functor of sets with one element on each algebra has an invertible projection of its de Rham
prestack to animated algebras; so has the de Rham prestack of the base scheme over itself.

## Main results

* `LanglandsSpectral.isIso_proj_functorDeRham_of_unique`
* `LanglandsSpectral.isIso_proj_schemeDeRham_point`
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory Limits LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The category of elements of a functor with one value is the category of algebras, so the
de Rham prestack of the functor is the whole of the animated algebras. -/
theorem isIso_proj_functorDeRham_of_unique (F : CommAlgCat.{u} k ⥤ Type u)
    [∀ R, Unique (F.obj R)] : IsIso ((functorDeRham k).obj F).proj := by
  let J : CommAlgCat.{u} k ⥤ F.Elements :=
    { obj := fun R => ⟨R, default⟩
      map := fun f => CategoryOfElements.homMk _ _ f (Subsingleton.elim _ _)
      map_id := fun _ => CategoryOfElements.ext F _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext F _ _ rfl }
  have hJ : CategoryOfElements.π F ⋙ J = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun x => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
      fun a b f => CategoryOfElements.ext F _ _ ?_
    obtain ⟨R, x⟩ := a
    obtain ⟨S, y⟩ := b
    obtain rfl : x = default := Subsingleton.elim _ _
    obtain rfl : y = default := Subsingleton.elim _ _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : IsIso (ClassicalPrestack.ofFunctor F).pointsProjection := by
    refine ⟨nerveMap J, ?_, rfl⟩
    ext n (c : ComposableArrows F.Elements n.unop.len)
    exact (CategoryTheory.Functor.assoc c _ _).trans ((congrArg (c ⋙ ·) hJ).trans c.comp_id)
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
    (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)) this

/-- The de Rham prestack of the base scheme over itself is the base. -/
theorem isIso_proj_schemeDeRham_point (k : Type u) [CommRing k] :
    IsIso (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj :=
  have (R : CommAlgCat.{u} k) : Unique (((Scheme.schemePoints (CommRingCat.of k)).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj R) :=
    ⟨⟨(Over.mkIdTerminal (X := Spec (CommRingCat.of k))).from _⟩,
      fun _ => (Over.mkIdTerminal (X := Spec (CommRingCat.of k))).hom_ext _ _⟩
  isIso_proj_functorDeRham_of_unique _

end LanglandsSpectral
