import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.RelativeLocalization.Lifting
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.FurtherNotions.AccessibleNerve.DiscreteColimits

/-!
# Full embeddings of categories in functors to spaces

## Main results

* `FurtherNotions.AccessibleNerve.isFullEmbedding_nerveMap`: nerves of full and faithful functors.
* `FurtherNotions.AccessibleNerve.isFullEmbedding_valueDiscrete`: functors to sets are a full
  subcategory of functors to spaces.
* `FurtherNotions.AccessibleNerve.homOfVertex_valueDiscrete`: the functor to spaces of one to sets.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherNotions.AccessibleNerve

variable {C E : Type (u + 1)} [Category.{u} C] [Category.{u} E]

/-- The nerve of a full and faithful functor is a full embedding. -/
theorem isFullEmbedding_nerveMap (F : C ⥤ E) [F.Full] [F.Faithful] :
    IsFullEmbedding (nerveMap F) ∧ imageClosure (nerveMap F) = nerveVertices F.essImage := by
  refine isFullEmbedding_of_lift (r := nerveMap F.toEssImage ≫ nerveToFull F.essImage) ?_ rfl ?_
  · rintro a b ⟨m⟩ ⟨x, ⟨i⟩⟩
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m
    have := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
    exact ⟨x, ⟨i ≪≫ asIso (nerve.homEquiv e)⟩⟩
  · have : IsIso (nerveToFull F.essImage) :=
      ⟨fullToNerve _, nerveToFull_fullToNerve _, fullToNerve_nerveToFull _⟩
    exact (isEquivalence_nerveMap_of_isEquivalence F.toEssImage).comp_isEquivalence
      (isEquivalence_of_isIso _)

variable (A : Type) [Category.{u} A]

/-- Functors to sets are a full subcategory of functors to spaces. -/
theorem isFullEmbedding_valueDiscrete : IsFullEmbedding (InfinityCat.valueDiscrete.{u} A) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : IsIso (FunctorNerve.ofFunctorNerve.{u} A (Type u)) :=
    ⟨FunctorNerve.toFunctorNerve A (Type u), FunctorNerve.ofFunctorNerve_toFunctorNerve,
      FunctorNerve.toFunctorNerve_ofFunctorNerve⟩
  exact (isEquivalence_of_isIso _).isFullEmbedding.1.comp (isFullEmbedding_discreteMap.ihom_map _)

variable {A}

/-- The map of nerves of a vertex of functors. -/
theorem homOfVertex_ofFunctorNerve (T : A ⥤ Type u) :
    homOfVertex ((FunctorNerve.ofFunctorNerve A (Type u)).app _ (nerveEquiv.symm T)) =
      FunctorNerve.mapOfFunctor T := by
  refine (LocalizationExistence.homOfVertex_curry_app _ _).trans ?_
  ext n x
  exact CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq (Category.id_comp _)

/-- The functor to spaces of a functor to sets. -/
theorem homOfVertex_valueDiscrete (T : A ⥤ Type u) :
    homOfVertex ((InfinityCat.valueDiscrete A).app _ (nerveEquiv.symm T)) =
      FunctorNerve.mapOfFunctor T ≫ discreteMap :=
  (homOfVertex_map discreteMap _).trans
    (congrArg (· ≫ discreteMap) (homOfVertex_ofFunctorNerve T))

end FurtherNotions.AccessibleNerve

end
