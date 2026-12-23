import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.FurtherTheory.QCModule
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap

/-!
# Pullback of sheaves as a functor of module categories

For a commuting square of maps `v : U' ⟶ U` and `w : V' ⟶ V` there is exactly one functor of
module categories that is pullback along `v` and `w`.  These functors compose.  For `w` the identity
they are linear, and for `v` the identity they are the base change along `w^*`.

## Main results

* `FurtherTheory.exists_isModulePullback`, `FurtherTheory.IsModulePullback.eq`
* `FurtherTheory.IsModulePullback.isLinearFunctor`
* `FurtherTheory.IsModulePullback.isPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [CommRing k] {U U' U'' V V' V'' : Prestack k} {g : U ⟶ V} {g' : U' ⟶ V'}
  {g'' : U'' ⟶ V''} {v : U' ⟶ U} {w : V' ⟶ V}

/-- Monoidal pullback along the identity is the identity. -/
theorem associativeFunctor_qcPullback_id (W : Prestack k) :
    associativeFunctor (qcPullback (𝟙 W)) (qcPullback_proj (𝟙 W)) = 𝟙 _ := by
  have h : qcPullback (𝟙 W) = 𝟙 _ := by
    rw [← cancel_mono (QCTensor W).ι, qcPullback_ι, simplicialPointsMap_id,
      MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight, Category.comp_id, Category.id_comp]
  apply Limits.pullback.hom_ext
  · rw [associativeFunctor, Limits.pullback.lift_fst, h, Category.comp_id, Category.id_comp]
  · exact (qcMonoidalPullback_proj (𝟙 W)).trans (Category.id_comp _).symm

/-- Monoidal pullback is contravariant. -/
private theorem associativeFunctor_qcPullback_comp (v : U' ⟶ U) (g : U ⟶ V) :
    associativeFunctor (qcPullback (v ≫ g)) (qcPullback_proj (v ≫ g)) =
      associativeFunctor (qcPullback g) (qcPullback_proj g) ≫
        associativeFunctor (qcPullback v) (qcPullback_proj v) :=
  qcMonoidalPullback_comp v g

/-- **Existence.**  A commuting square gives a pullback functor of module categories. -/
theorem exists_isModulePullback (h : v ≫ g = g' ≫ w) :
    ∃ S : (qcModule g).left ⟶ (qcModule g').left, IsModulePullback v w S :=
  exists_moduleMap (isMonoidalFunctor_associativeFunctor_qcPullback v).2.2
    ((associativeFunctor_qcPullback_comp v g).symm.trans
      (Eq.trans (by simp only [h]) (associativeFunctor_qcPullback_comp g' w)))

namespace IsModulePullback

variable {S : (qcModule g).left ⟶ (qcModule g').left}

/-- **Uniqueness.** -/
theorem eq (hS : IsModulePullback v w S) {S' : (qcModule g).left ⟶ (qcModule g').left}
    (hS' : IsModulePullback v w S') : S = S' :=
  moduleMap_ext (hS.1.trans hS'.1.symm) (hS.2.trans hS'.2.symm)

/-- Pullback along identities is the identity. -/
theorem refl (g : U ⟶ V) : IsModulePullback (g := g) (𝟙 U) (𝟙 V) (𝟙 _) := by
  refine ⟨?_, ?_⟩
  · rw [associativeFunctor_qcPullback_id, Category.id_comp, Category.comp_id]
  · rw [associativeFunctor_qcPullback_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

/-- Pullbacks compose. -/
theorem comp (hS : IsModulePullback v w S) {v' : U'' ⟶ U'} {w' : V'' ⟶ V'}
    {S' : (qcModule g').left ⟶ (qcModule g'').left} (hS' : IsModulePullback v' w' S') :
    IsModulePullback (v' ≫ v) (w' ≫ w) (S ≫ S') := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, hS'.1, reassoc_of% hS.1, associativeFunctor_qcPullback_comp]
  · rw [Category.assoc, hS'.2, reassoc_of% hS.2, associativeFunctor_qcPullback_comp,
      CategoryTheory.Functor.map_comp]

/-- The sheaf acted on goes to its pullback. -/
theorem source (hS : IsModulePullback v w S) :
    S ≫ markedEdge g' ≫ arrowEnd _ 0 = (markedEdge g ≫ arrowEnd _ 0) ≫
      associativeFunctor (qcPullback v) (qcPullback_proj v) := by
  rw [reassoc_of% hS.2, map_arrowEnd, Category.assoc]

/-- **Pullback is linear** over sheaves on the base. -/
theorem isLinearFunctor {g' : U' ⟶ V} {S : (qcModule g).left ⟶ (qcModule g').left}
    (hS : IsModulePullback v (𝟙 V) S) :
    IsLinearFunctor (associativeMonoidal (qcProj V)) (qcModule g).hom (qcModule g').hom S := by
  have hm := fun {X Y : Prestack k} (f : X ⟶ Y) => isMonoidalFunctor_associativeFunctor_qcPullback f
  refine isLinearFunctor_moduleMap (hm g).1.isCoCartesianFibration (hm g).2.1.isCoCartesianFibration
    (hm g').2.1.isCoCartesianFibration (hm g).2.2 (hm g').2.2 (hm v).2.2 ?_ hS.source
  exact hS.1.trans ((congrArg (_ ≫ ·) (associativeFunctor_qcPullback_id V)).trans
    (Category.comp_id _))

/-- **Restriction of the action is a base change** along pullback of the acting sheaves. -/
theorem isPullback {g' : U ⟶ V'} {S : (qcModule g).left ⟶ (qcModule g').left}
    (hS : IsModulePullback (𝟙 U) w S) (h : g = g' ≫ w) :
    IsPullback S (qcModule g).hom (qcModule g').hom
      (associativeFunctor (qcPullback w) (qcPullback_proj w)) := by
  refine isPullback_moduleMap ?_ hS.1 (hS.2.trans ?_)
  · subst h
    exact associativeFunctor_qcPullback_comp g' w
  · exact (congrArg (fun m => markedEdge g ≫ (ihom (Δ[1] : SSet.{u + 1})).map m)
      (associativeFunctor_qcPullback_id U)).trans
        ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

end IsModulePullback

end FurtherTheory
