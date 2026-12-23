import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts

/-!
# Inert morphisms of the associative operad

A morphism of the associative ∞-operad over an inert map of pointed finite sets is coCartesian.  So
an algebra over this operad carries inclusions of intervals to coCartesian edges.

## Main results

* `InfinityCat.isInertEdgeOver_forgetMap`
* `InfinityCat.IsOperadMap.isDeltaAlg_intervals`
-/

universe u

open CategoryTheory SSet Simplicial Limits FurtherTheory

namespace InfinityCat

/-- In the associative ∞-operad the edges over inert maps are inert. -/
theorem isInertEdgeOver_forgetMap {e : assNerve.{u} _⦋1⦌}
    (he : NFin.IsInertEdge (AssociativeCut.forgetMap.app _ e)) :
    IsInertEdgeOver AssociativeCut.forgetMap e := by
  have h : AssociativeCut.forgetMap.{u} = assProj ≫ nfinIso.inv := rfl
  have h' : AssociativeCut.forgetMap.{u} ≫ nfinIso.hom = assProj := by
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨he, IsCoCartesianEdge.of_isPullback (t := 𝟙 _) (g := nfinIso.hom) (p := assProj)
    (IsPullback.of_horiz_isIso ⟨by rw [h', Category.id_comp]⟩)
      ((InertLifts.isCocartesianEdge_iff _ _).1 (AssCocartesian.isCocartesianEdge_assProj e ?_))⟩
  rw [← h']
  exact (inert_nfinIso_hom_iff _).2 he

namespace IsOperadMap

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {A : assNerve.{u} ⟶ V}
  (hA : IsOperadMap AssociativeCut.forgetMap q A)

include hA

/-- On the intervals an associative algebra lies over the cut functor. -/
theorem intervals_comp :
    (AssociativeCut.simplexMap ≫ cutNerve ≫ A) ≫ q = 𝟙 _ ≫ NDelta.cut.{u} 1 := by
  rw [Category.assoc, Category.assoc, hA.1, Category.id_comp]
  exact AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap

/-- **An associative algebra is an algebra on the intervals**: it carries their inclusions to
coCartesian edges. -/
theorem isDeltaAlg_intervals : IsDeltaAlg (𝟙 _) (associativeMonoidal q)
    (pullback.lift (AssociativeCut.simplexMap ≫ cutNerve ≫ A) (𝟙 _) hA.intervals_comp) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ he =>
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q _) ?_⟩
  rw [← NatTrans.comp_app_apply, pullback.lift_fst]
  exact (hA.2 _ (isInertEdgeOver_forgetMap ((congrArg (fun φ : NDelta.{u} 1 ⟶ NFin.{u} =>
    NFin.IsInertEdge (φ.app _ e)) AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap).mpr
      (DeltaN.existsUnique_cut_map_eq_some_of_isInert he)))).2

end IsOperadMap

end InfinityCat
