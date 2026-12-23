import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.NerveClassified

/-!
# Yoneda embeddings from one mapping-space functor

A functor that is naturally equivalent to one that classifies a left fibration classifies it too.
So as soon as one functor `F : Cᵒᵖ × C ⟶ Spaces` classifies the twisted arrows of a quasicategory
`C`, the Yoneda embeddings of `C` are exactly the maps naturally equivalent to the adjoint of `F`.
For the coherent nerve of a simplicial category with Kan mapping objects, `F` is given by the
mapping objects.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `FurtherNotions.YonedaRigid.isYonedaEmbedding_iff`
* `FurtherNotions.YonedaRigid.isYonedaEmbedding_nerve_iff`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet SimplicialCategory
open InfinityCat InfinityFoundations
open CobordismGeneral.Localisation (natEquiv_curry natEquiv_uncurry)

noncomputable section

namespace FurtherNotions.YonedaRigid

/-- A functor naturally equivalent to one that classifies a left fibration classifies it. -/
theorem isClassifiedBySpaces_of_areNaturallyEquivalent {B E : SSet.{w + 1}} [Quasicategory B]
    {p : E ⟶ B} {F G : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces p F)
    (h : AreNaturallyEquivalent F G) : IsClassifiedBySpaces p G := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨hp, χ, hχ⟩ := hF
  have hπ : leftFibrations pointedSpacesProjection.{w} := leftFibrations_pointedSpacesProjection
  obtain ⟨e, he, -⟩ := hπ.isCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent
    h (IsPullback.of_hasPullback F pointedSpacesProjection).flip
      (IsPullback.of_hasPullback G pointedSpacesProjection).flip
  exact ⟨hp, χ ≫ e, hχ.trans_of_leftFibrations hp (leftFibrations_classifiedFibration_proj G) he⟩

variable {C : SSet.{w + 1}} {F : C.op ⊗ C ⟶ kanComplexNerve.{w}}

/-- The adjoint of a functor in two variables has it as its adjoint functor. -/
theorem isYonedaEmbedding_curry_iff :
    IsYonedaEmbedding (curry F) ↔ IsClassifiedBySpaces C.twistedDiagonal F := by
  rw [IsYonedaEmbedding, adjointFunctor, InfinityFoundations.evaluation, ← uncurry_eq,
    uncurry_curry]

/-- **Yoneda embeddings from one mapping-space functor.** -/
theorem isYonedaEmbedding_iff [Quasicategory C] (hF : IsClassifiedBySpaces C.twistedDiagonal F)
    {j : C ⟶ presheaves.{w} C} : IsYonedaEmbedding j ↔ AreNaturallyEquivalent j (curry F) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensor
  have : Quasicategory (presheaves.{w} C) :=
    inferInstanceAs (Quasicategory ((ihom C.op).obj kanComplexNerve.{w}))
  rw [← curry_uncurry j, isYonedaEmbedding_curry_iff]
  refine ⟨fun h => areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_curry (h.natEquiv hF)),
    fun h => isClassifiedBySpaces_of_areNaturallyEquivalent hF
      (areNaturallyEquivalent_iff_natEquiv.2 ?_)⟩
  have h' := natEquiv_uncurry (areNaturallyEquivalent_iff_natEquiv.1 h.symm)
  rwa [uncurry_curry, uncurry_curry] at h'

/-- **The Yoneda embeddings of a coherent nerve** are the maps naturally equivalent to the one
that sends an object to the presheaf of mapping objects into it. -/
theorem isYonedaEmbedding_nerve_iff {D : Type (w + 1)} [Category.{w} D] [SimplicialCategory D]
    [∀ X Y : D, KanComplex (sHom X Y)]
    {j : SimplicialNerve D ⟶ presheaves.{w} (SimplicialNerve D)} :
    IsYonedaEmbedding j ↔ AreNaturallyEquivalent j (curry (homNerve D)) := by
  have : Quasicategory (SimplicialNerve D) := CoherentNerve.quasicategory_simplicialNerve
  exact isYonedaEmbedding_iff (isClassifiedBySpaces_homNerve D)

end FurtherNotions.YonedaRigid
