/-
Universal elements of linear functors.
-/
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Universal elements of linear functors

A linear functor from a finite semisimple category to finite-dimensional vector spaces has a
universal element.  When such functors depend functorially on the objects of a category, so do their
universal elements.

## Main results

* `exists_universalElement`: one functor.
* `exists_universalElements`: a family of functors.
-/

universe u u₁

open CategoryTheory Limits TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear k C]
  [IsFiniteAbelian k C] [IsSemisimple C]

/-- A linear functor from a finite semisimple category to finite-dimensional vector spaces has a
universal element. -/
theorem exists_universalElement (N : C ⥤ ModuleCat.{u} k) [N.Additive] [N.Linear k]
    (hN : ∀ s, FiniteDimensional k (N.obj s)) :
    ∃ (V : C) (v : N.obj V), ∀ s, Function.Bijective fun m : V ⟶ s => N.map m v := by
  let N' : C ⥤ FGModuleCat.{u} k := ObjectProperty.lift _ N hN
  have : N'.Additive := ⟨ObjectProperty.hom_ext _ N.map_add⟩
  have : N'.Linear k := ⟨fun f c => ObjectProperty.hom_ext _ (N.map_smul c f)⟩
  have := preservesFiniteLimits_of_isSemisimple k N'
  have := IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits (k := k) N' inferInstance
  let K := FGModuleCat.of k k
  let adj := Adjunction.ofIsRightAdjoint N'
  refine ⟨N'.leftAdjoint.obj K, (adj.unit.app K).hom.hom (1 : k), fun s => ?_⟩
  have h : Function.Bijective fun f : K ⟶ N'.obj s => f.hom.hom (1 : k) :=
    ⟨fun f g h => FGModuleCat.hom_ext (LinearMap.ext_ring h), fun w =>
      ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ w),
        LinearMap.toSpanSingleton_apply_one k _ w⟩⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    (h.comp (adj.homEquiv K s).bijective)
  exact congrArg (fun f : K ⟶ N'.obj s => f.hom.hom (1 : k)) (adj.homEquiv_unit K s g)

/-- Universal elements of linear functors that depend functorially on the objects of a category, for
morphisms that act by isomorphisms. -/
theorem exists_universalElements {Q : Type*} [Category Q] (M : Q ⥤ C ⥤ ModuleCat.{u} k)
    (hM : ∀ q, (M.obj q).Additive ∧ (M.obj q).Linear k)
    (hM' : ∀ q s, FiniteDimensional k ((M.obj q).obj s))
    (hi : ∀ {q r : Q} (u : q ⟶ r), IsIso (M.map u)) :
    ∃ (V : Q ⥤ C) (v : ∀ q, (M.obj q).obj (V.obj q)), (∀ {q r : Q} (u : q ⟶ r), IsIso (V.map u)) ∧
      (∀ {q r : Q} (u : q ⟶ r), (M.map u).app _ ((M.obj q).map (V.map u) (v q)) = v r) ∧
        ∀ q s, Function.Bijective fun m : V.obj q ⟶ s => (M.obj q).map m (v q) := by
  have h q : ∃ (V : C) (v : (M.obj q).obj V), ∀ s, Function.Bijective fun m : V ⟶ s =>
      (M.obj q).map m v := by
    obtain ⟨_, _⟩ := hM q
    exact exists_universalElement (M.obj q) (hM' q)
  choose V v hv using h
  have hb {q r : Q} (u : q ⟶ r) (s : C) : Function.Bijective fun m : V q ⟶ s =>
      (M.map u).app s ((M.obj q).map m (v q)) := by
    have := hi u
    exact (ConcreteCategory.bijective_of_isIso ((M.map u).app s)).comp (hv q s)
  choose φ hφ using fun {q r : Q} (u : q ⟶ r) => (hb u (V r)).2 (v r)
  have hc {q r : Q} (u : q ⟶ r) {s : C} (m : V r ⟶ s) :
      (M.map u).app s ((M.obj q).map (φ u ≫ m) (v q)) = (M.obj r).map m (v r) := by
    rw [(M.obj q).map_comp, ModuleCat.comp_apply, ← hφ u]
    exact ConcreteCategory.congr_hom ((M.map u).naturality m) _
  refine ⟨{
    obj := V
    map := φ
    map_id := fun q => (hb (𝟙 q) _).1 ((hφ (𝟙 q)).trans (by simp))
    map_comp := fun {q r t} u u' => (hb (u ≫ u') _).1 ((hφ (u ≫ u')).trans ?_) }, v,
      fun {q r} u => isIso_of_coyoneda_map_bijective _ fun s => ?_, hφ, hv⟩
  · refine (hφ u').symm.trans ((congrArg ((M.map u').app (V t)) (hc u (φ u')).symm).trans ?_)
    simp only [M.map_comp, NatTrans.comp_app, ModuleCat.comp_apply]
  · refine (Function.Bijective.of_comp_iff' (hb u s) _).1 ?_
    exact (congrArg Function.Bijective (funext fun m => (hc u m).symm)).mp (hv r s)

end FurtherProofs.MultifusionClassification
