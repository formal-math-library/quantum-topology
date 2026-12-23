import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorPresentable
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.FibrewiseCriterion

/-!
# Cocontinuous functors to powers

A functor to a power of a cocomplete infinity-category is cocontinuous, or inverts a class of edges,
exactly when it does so pointwise.

## Main results

* `InfinityCat.BarRealization.cocontinuousMaps_ihom`, for functors out of an infinity-category.
* `InfinityCat.BarRealization.cocontinuousOnValues_ihom`, for functors out of the elements of a
  diagram.
-/

universe w u

open CategoryTheory Simplicial SSet

namespace InfinityCat.BarRealization

variable {E Y : SSet.{u}} [Quasicategory E]

/-- A functor to a power of a cocomplete infinity-category preserves small colimits exactly when it
does so pointwise. -/
theorem preservesSmallColimits_iff_evalAt (hE : SSet.IsCocomplete.{w} E) {A : SSet.{u}}
    [Quasicategory A] (G : A ⟶ (ihom Y).obj E) :
    SSet.PreservesSmallColimits.{w} G ↔
      ∀ y, SSet.PreservesSmallColimits.{w} (G ≫ SSet.evalAt E y) :=
  ⟨fun h y => PresentableObj.preservesSmallColimits_comp h
    (FurtherTheory.preservesSmallColimits_evalAt hE y),
    FurtherTheory.preservesSmallColimits_of_evalAt⟩

/-- The cocontinuous functors to a power. -/
theorem cocontinuousMaps_ihom (hE : SSet.IsCocomplete.{w} E) (A : SSet.{u}) [Quasicategory A] :
    cocontinuousMaps.{w} A ((ihom Y).obj E) = powerClass Y (cocontinuousMaps.{w} A E) := by
  ext G
  exact (preservesSmallColimits_iff_evalAt hE (homOfVertex G)).trans (forall_congr' fun y =>
    iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} (homOfVertex_diagramVertex_eq _).symm))

/-- A functor to a power inverts a class of edges exactly when it does so pointwise. -/
theorem invertsEdges_iff_evalAt {A : SSet.{u}} {S : A _⦋1⦌ → Prop} (G : A ⟶ (ihom Y).obj E) :
    LocalizationExistence.InvertsEdges S G ↔
      ∀ y, LocalizationExistence.InvertsEdges S (G ≫ SSet.evalAt E y) :=
  ⟨fun h y c hc => LocalizationExistence.isInvertibleEdge_app (SSet.evalAt E y) (h c hc),
    fun h c hc => isInvertibleEdge_of_components (Edge.mk' (G.app _ c)) fun y => h y c hc⟩

/-- The functors to a power that are cocontinuous on every value. -/
theorem cocontinuousOnValues_ihom (hE : SSet.IsCocomplete.{w} E) {K : SSet.{u}}
    (q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    cocontinuousOnValues.{w} q ((ihom Y).obj E) = powerClass Y (cocontinuousOnValues.{w} q E) := by
  ext G
  have h₁ : G ∈ invertingVertices (IsTransportEdge CatObj.forget q) ((ihom Y).obj E) ↔
      ∀ y, diagramVertex (homOfVertex G ≫ SSet.evalAt E y) ∈
        invertingVertices (IsTransportEdge CatObj.forget q) E :=
    (CatTransfer.invertsEdges_homOfVertex_iff G).symm.trans ((invertsEdges_iff_evalAt _).trans
      (forall_congr' fun y => (iff_of_eq (congrArg (LocalizationExistence.InvertsEdges _)
        (homOfVertex_diagramVertex_eq _).symm)).trans (CatTransfer.invertsEdges_homOfVertex_iff _)))
  have h₂ : ∀ k, SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫ homOfVertex G) ↔
      ∀ y, SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫
        homOfVertex (diagramVertex (homOfVertex G ≫ SSet.evalAt E y))) := fun k => by
    have : Quasicategory (CatInfty.obj (q.app _ ⟨k⟩)).obj := (CatInfty.obj _).property
    exact (preservesSmallColimits_iff_evalAt hE _).trans (forall_congr' fun y => iff_of_eq
      (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homOfVertex_diagramVertex_eq _).symm))))
  exact (and_congr h₁ ((forall_congr' h₂).trans forall_comm)).trans forall_and.symm

end InfinityCat.BarRealization
