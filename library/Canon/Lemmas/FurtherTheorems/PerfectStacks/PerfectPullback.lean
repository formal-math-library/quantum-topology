import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.FurtherTheorems.PerfectStacks.DualisableFamilies

/-!
# Pullback of perfect complexes

Pullback of perfect complexes is the restriction of pullback of quasi-coherent sheaves, so it is
functorial and monoidal.

## Main results

* `FurtherTheorems.PerfectStacks.perfMonoidalPullback_id`
* `FurtherTheorems.PerfectStacks.perfMonoidalPullback_comp`
* `FurtherTheorems.PerfectStacks.isMonoidalFunctor_perfMonoidalPullback`
-/

universe u

open CategoryTheory Simplicial Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- Pullback of perfect complexes is that of quasi-coherent sheaves. -/
theorem perfMonoidalPullback_fst (f : X ⟶ Y) :
    perfMonoidalPullback f ≫ pullback.fst _ _ ≫ (perfTensor X).ι =
      pullback.fst _ _ ≫ (perfTensor Y).ι ≫ qcPullback f := by
  rw [perfMonoidalPullback, pullback.map, pullback.lift_fst_assoc, Category.assoc, Subcomplex.lift_ι]

/-- Pullback of perfect complexes lies over `N(Δᵒᵖ)`. -/
theorem perfMonoidalPullback_proj (f : X ⟶ Y) :
    perfMonoidalPullback f ≫ associativeMonoidal (perfProj X) = associativeMonoidal (perfProj Y) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- Maps into the perfect complexes over `N(Δᵒᵖ)` agree if their composites with the inclusion in
the quasi-coherent sheaves do. -/
theorem perf_hom_ext {T : SSet.{u + 1}} {a b : T ⟶ associativeMonoidalTotal (perfProj X)}
    (h : a ≫ pullback.fst _ _ ≫ (perfTensor X).ι = b ≫ pullback.fst _ _ ≫ (perfTensor X).ι)
    (h' : a ≫ associativeMonoidal (perfProj X) = b ≫ associativeMonoidal (perfProj X)) : a = b :=
  pullback.hom_ext ((cancel_mono (perfTensor X).ι).1 (by simpa only [Category.assoc] using h)) h'

/-- Pullback of perfect complexes along the identity is the identity. -/
theorem perfMonoidalPullback_id (X : Prestack k) : perfMonoidalPullback (𝟙 X) = 𝟙 _ := by
  have h : qcPullback (𝟙 X) = 𝟙 _ := by
    rw [← cancel_mono (QCTensor X).ι, qcPullback_ι, simplicialPointsMap_id,
      MonoidalClosed.pre_id, NatTrans.id_app, MonoidalCategory.id_whiskerRight, Category.comp_id,
      Category.id_comp]
  refine perf_hom_ext ?_ ?_
  · rw [perfMonoidalPullback_fst, h, Category.comp_id, Category.id_comp]
  · rw [perfMonoidalPullback_proj, Category.id_comp]

/-- Pullback of perfect complexes along a composite is the composite. -/
theorem perfMonoidalPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    perfMonoidalPullback (f ≫ g) = perfMonoidalPullback g ≫ perfMonoidalPullback f := by
  refine perf_hom_ext ?_ ?_
  · rw [perfMonoidalPullback_fst, Category.assoc, perfMonoidalPullback_fst, qcPullback_comp,
      reassoc_of% (perfMonoidalPullback_fst g)]
  · rw [perfMonoidalPullback_proj, Category.assoc, perfMonoidalPullback_proj,
      perfMonoidalPullback_proj]

/-- Pullback of perfect complexes is symmetric monoidal. -/
theorem isSymMonFunctor_perfPullback (f : X ⟶ Y) :
    IsSymMonFunctor (perfProj Y) (perfProj X)
      (Subcomplex.lift ((perfTensor Y).ι ≫ qcPullback f) (range_qcPullback_le f)) := by
  refine ⟨?_, fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ ?_⟩
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, qcPullback_proj]
  · exact (FurtherTheory.QCPullback.isSymMonFunctor f).2 _ ((isSymMonFunctor_perfTensor_ι Y).2 e he)

/-- Pullback of perfect complexes is a monoidal functor. -/
theorem isMonoidalFunctor_perfMonoidalPullback (f : X ⟶ Y) :
    IsMonoidalFunctor (associativeMonoidal (perfProj Y)) (associativeMonoidal (perfProj X))
      (perfMonoidalPullback f) := by
  refine ⟨perfMonoidalPullback_proj f, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := (isSymMonFunctor_perfPullback f).2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isSymmetricMonoidal_perfProj Y).isCoCartesianFibration
      (IsPullback.of_hasPullback (perfProj Y) (NDelta.cut 1)) e).2 he)
  exact (congrArg
    (fun φ : associativeMonoidalTotal (perfProj Y) ⟶ (perfTensor X : SSet.{u + 1}) =>
    IsCoCartesianEdge (perfProj X) (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr h

end FurtherTheorems.PerfectStacks
