import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Presheaves
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.SpacesPointsComposition

/-!
# Maps from the point to a space

In the infinity-category of spaces the maps from the point to a space form a space equivalent to it.

## Main results

* `InfinityCat.exists_isWeakEquivalence_mapSpace_point`
-/

universe w

open CategoryTheory Simplicial SimplicialCategory SSet

noncomputable section

namespace InfinityCat

/-- **Maps from the point to a space** form a space equivalent to it. -/
theorem exists_isWeakEquivalence_mapSpace_point (x : infinityCategoryOfSpaces.{w} _⦋0⦌) :
    ∃ f : SSet.uliftFunctor.{w + 1}.obj (simplexSpace x 0) ⟶
      SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point x,
        HigherCat.IsWeakEquivalence f := by
  have : ∀ A B : Kan.{w}, KanComplex (sHom A B) := fun A B ↦
    have : KanComplex B.obj := B.property
    inferInstanceAs (KanComplex ((ihom A.obj).obj B.obj))
  let P : Kan.{w} := kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩
  let X : Kan.{w} := x.obj ⟨⟨0⟩⟩
  have (c : SimplexCategoryᵒᵖ) : Unique (P.obj.obj c) := stdSimplex.objEquiv.unique
  let p : X.obj ⟶ sHom P X :=
    { app d := ↾fun v ↦ pointSimplex v
      naturality d d' θ := by
        ext v
        exact (pointSimplex_map θ v).symm }
  have : IsIso p := by
    refine (NatTrans.isIso_iff_isIso_app p).2 fun n ↦ (isIso_iff_bijective _).2 ?_
    exact Function.bijective_iff_has_inverse.2
      ⟨pointValue, pointValue_pointSimplex, pointSimplex_pointValue⟩
  obtain ⟨ν, hν⟩ : ∃ ν : CoherentNerve.liftedHom P X ⟶
      SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point x,
        HigherCat.IsWeakEquivalence ν := by
    rw [KanNerveConstColimit.eq_vertexOf x, KanNerveConstColimit.eq_vertexOf kanComplexNerve.point]
    obtain ⟨ν, -, h⟩ := FurtherTheory.AnimatedEquivalence.exists_mappingUnit P X
    exact ⟨ν, h⟩
  exact ⟨_, (HigherCat.isWeakEquivalence_of_isIso (SSet.uliftFunctor.{w + 1}.map p)).comp hν⟩

end InfinityCat
