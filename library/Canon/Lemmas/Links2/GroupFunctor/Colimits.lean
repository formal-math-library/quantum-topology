/-
Colimits of representations of a group functor.
-/
import Canon.Published2.GroupFunctor.Rep
import Mathlib.CategoryTheory.Limits.Creates

/-!
# Colimits of representations of a group functor

Extension of scalars commutes with colimits of modules. So a point of `G(R)` acts on `R ⊗ V` for a
colimit `V` of the modules of a diagram of representations, and `V` with these actions is the
colimit of the representations: the functor that forgets the actions creates colimits.
-/

universe u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {J : Type*} [Category J] {F : J ⥤ Rep G} {c : Cocone (F ⋙ forget G)} (hc : IsColimit c)

/-- A leg of a cocone under the modules of a diagram of representations, as a linear map. -/
private abbrev leg (c : Cocone (F ⋙ forget G)) (j : J) : F.obj j →ₗ[k] c.pt := (c.ι.app j).hom

include hc in
/-- Linear maps out of a colimit of modules are determined on the terms. -/
private theorem linearMap_ext {M : Type u} [AddCommGroup M] [Module k M] {f g : c.pt →ₗ[k] M}
    (h : ∀ j, f ∘ₗ leg c j = g ∘ₗ leg c j) : f = g :=
  congrArg ModuleCat.Hom.hom (hc.hom_ext (f := ModuleCat.ofHom f) (f' := ModuleCat.ofHom g)
    fun j ↦ ModuleCat.hom_ext (h j))

include hc in
/-- Linear maps out of `R ⊗ V`, for a colimit `V` of modules, are determined on the terms. -/
private theorem baseChange_ext {R : Type u} [CommRing R] [Algebra k R] {M : Type u}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] {f g : R ⊗[k] c.pt →ₗ[R] M}
    (h : ∀ j, f ∘ₗ (leg c j).baseChange R = g ∘ₗ (leg c j).baseChange R) : f = g := by
  refine hom_ext_one_tmul fun v ↦ ?_
  have e := linearMap_ext hc (f := f.restrictScalars k ∘ₗ TensorProduct.mk k R c.pt 1)
    (g := g.restrictScalars k ∘ₗ TensorProduct.mk k R c.pt 1) fun j ↦ LinearMap.ext fun w ↦ by
      simpa using LinearMap.congr_fun (h j) (1 ⊗ₜ w)
  exact LinearMap.congr_fun e v

/-- The actions on the terms are compatible. -/
private theorem act_compat (R : CommAlgCat.{u} k) (g : G.obj R) {i j : J} (f : i ⟶ j)
    (w : F.obj i) :
    (leg c j).baseChange R ((F.obj j).act R g (1 ⊗ₜ Hom.toLinearMap (F.map f) w)) =
      (leg c i).baseChange R ((F.obj i).act R g (1 ⊗ₜ w)) := by
  have h := LinearMap.congr_fun ((F.map f).2 R g) (1 ⊗ₜ w)
  have e : leg c j ∘ₗ Hom.toLinearMap (F.map f) = leg c i := congrArg ModuleCat.Hom.hom (c.w f)
  rw [← e, LinearMap.baseChange_comp]
  exact congrArg ((leg c j).baseChange R) h

variable (c) in
/-- The images of the elements `1 ⊗ w` under a point of `G(R)`, as a cocone. -/
@[simps]
private def actCocone (R : CommAlgCat.{u} k) (g : G.obj R) : Cocone (F ⋙ forget G) where
  pt := ModuleCat.of k (R ⊗[k] c.pt)
  ι :=
    { app j := ModuleCat.ofHom (((leg c j).baseChange R ∘ₗ (F.obj j).act R g).restrictScalars k ∘ₗ
        TensorProduct.mk k R (F.obj j) 1)
      naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext (act_compat R g f)) }

/-- The images of the elements `1 ⊗ v` under a point of `G(R)`, for `v` in a colimit of the
modules. -/
private def colimitMap (R : CommAlgCat.{u} k) (g : G.obj R) : c.pt →ₗ[k] R ⊗[k] c.pt :=
  (hc.desc (actCocone c R g)).hom

private theorem colimitMap_leg (R : CommAlgCat.{u} k) (g : G.obj R) (j : J) (w : F.obj j) :
    colimitMap hc R g (leg c j w) = (leg c j).baseChange R ((F.obj j).act R g (1 ⊗ₜ w)) :=
  ConcreteCategory.congr_hom (hc.fac (actCocone c R g) j) w

/-- The action of a point of `G(R)` on `R ⊗ V`, for a colimit `V` of the modules. -/
private def colimitAct (R : CommAlgCat.{u} k) (g : G.obj R) : Module.End R (R ⊗[k] c.pt) :=
  (colimitMap hc R g).liftBaseChange R

private theorem colimitAct_one_tmul (R : CommAlgCat.{u} k) (g : G.obj R) (v : c.pt) :
    colimitAct hc R g (1 ⊗ₜ v) = colimitMap hc R g v :=
  (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

/-- The action on `R ⊗ V` is the one on the terms. -/
private theorem colimitAct_leg (R : CommAlgCat.{u} k) (g : G.obj R) (j : J) :
    colimitAct hc R g ∘ₗ (leg c j).baseChange R = (leg c j).baseChange R ∘ₗ (F.obj j).act R g :=
  hom_ext_one_tmul fun w ↦ (colimitAct_one_tmul hc R g _).trans (colimitMap_leg hc R g j w)

private theorem colimitAct_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (v : c.pt) :
    colimitAct hc S ((G.map φ).hom g) (1 ⊗ₜ v) =
      φ.hom.toLinearMap.rTensor c.pt (colimitAct hc R g (1 ⊗ₜ v)) := by
  rw [colimitAct_one_tmul, colimitAct_one_tmul]
  refine LinearMap.congr_fun (g := φ.hom.toLinearMap.rTensor c.pt ∘ₗ colimitMap hc R g)
    (linearMap_ext hc fun j ↦ LinearMap.ext fun w ↦ ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, colimitMap_leg,
    colimitMap_leg, LinearMap.rTensor_baseChange, act_map]

/-- The colimit of the modules of a diagram of representations, as a representation. -/
private def colimitRep : Rep G where
  carrier := c.pt
  ρ := representationOfEnd
    (fun R ↦
      { toFun := colimitAct hc R
        map_one' := baseChange_ext hc fun j ↦ by
          rw [colimitAct_leg, map_one]
          rfl
        map_mul' g h := baseChange_ext hc fun j ↦ by
          rw [colimitAct_leg, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_assoc, colimitAct_leg]
          exact congrArg (· ∘ₗ (F.obj j).act R h) (colimitAct_leg hc R g j).symm })
    (colimitAct_map hc)

/-- A linear map out of a colimit of the modules is a morphism of representations when its
restrictions to the terms are. -/
private theorem mem_homSubmodule {W : Rep G} {φ : c.pt →ₗ[k] W} (s : ∀ j, F.obj j ⟶ W)
    (hs : ∀ j, φ ∘ₗ leg c j = Hom.toLinearMap (s j)) : φ ∈ homSubmodule (colimitRep hc) W :=
  fun R g ↦ baseChange_ext hc fun j ↦ by
    have h : φ.baseChange R ∘ₗ (leg c j).baseChange R = (s j).1.baseChange R :=
      (LinearMap.baseChange_comp ..).symm.trans (congrArg (LinearMap.baseChange R) (hs j))
    refine (congrArg (W.act R g ∘ₗ ·) h).trans (((s j).2 R g).trans ?_)
    exact (congrArg (· ∘ₗ (F.obj j).act R g) h).symm.trans
      (congrArg (φ.baseChange R ∘ₗ ·) (colimitAct_leg hc R g j).symm)

/-- The cocone of representations over a colimit of the modules, which is a colimit. -/
private def liftsToColimit : LiftsToColimit F (forget G) c hc where
  liftedCocone :=
    { pt := colimitRep hc
      ι :=
        { app j := ⟨leg c j, fun R g ↦ colimitAct_leg hc R g j⟩
          naturality i j f := hom_ext (congrArg ModuleCat.Hom.hom (c.ι.naturality f)) } }
  validLift := Cocone.ext (Iso.refl _)
  makesColimit :=
    { desc s := ⟨(hc.desc ((forget G).mapCocone s)).hom, mem_homSubmodule hc s.ι.app fun j ↦
        congrArg ModuleCat.Hom.hom (hc.fac ((forget G).mapCocone s) j)⟩
      fac s j := hom_ext (congrArg ModuleCat.Hom.hom (hc.fac ((forget G).mapCocone s) j))
      uniq s m hm := hom_ext (congrArg ModuleCat.Hom.hom (hc.uniq ((forget G).mapCocone s)
        ((forget G).map m) fun j ↦ congrArg (forget G).map (hm j))) }

variable (G) in
/-- A morphism of representations that is an isomorphism of modules is an isomorphism. -/
instance reflectsIsomorphisms_forget : (forget G).ReflectsIsomorphisms where
  reflects f _ := (isoOfLinearEquiv (asIso ((forget G).map f)).toLinearEquiv f.2).isIso_hom

variable (G) in
/-- **The functor that forgets the action of a group functor creates colimits**: the colimit of
representations is the one of their modules, with the action that the terms induce. -/
instance createsColimitsForget : CreatesColimitsOfSize (forget G) where
  CreatesColimitsOfShape := ⟨createsColimitOfReflectsIso fun _ hc ↦ liftsToColimit hc⟩

end Published2.GroupFunctor.Rep
