/-
Balanced functors of bimodule categories as bimodule functors to categories of module functors.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.BimoduleBalancedFunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation

/-!
# Currying balanced functors

A balanced functor `M × P ⥤ L` of bimodule categories is a bimodule functor from `P` to the
category of cocontinuous module functors from `M` to `L`.  It is centred if the balanced functor
carries the centred structures.

## Main definitions and results

* `Published3.Links.CurriedBalanced.curry`: the functor from `P` to module functors.
* `Published3.Links.CurriedBalanced.curryFunctor`: it is a functor of bimodule categories.
* `Published3.Links.CurriedBalanced.isCentered_curryFunctor`: it is centred.
-/

open CategoryTheory Limits MonoidalCategory Canon Canon.CocontinuousModuleFunctor
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Published3.Links.CurriedBalanced

universe w v v₁ u u₁

section Shrink

variable {X : Type u₁} [Category.{v₁} X] [LocallySmall.{v} X] {A P : Type*} [Category A]
  [MonoidalCategory A] [Category P] (F : P ⥤ X)

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction

/-- The action on the copy of a morphism with small spaces of morphisms. -/
theorem actionHomRight_functor_map [MonoidalLeftAction A X] (a : A) {x y : X} (f : x ⟶ y) :
    a ⊴ₗ (ShrinkHoms.functor.{v} X).map f = (ShrinkHoms.functor.{v} X).map (a ⊴ₗ f) :=
  congrArg (fun t => (ShrinkHoms.functor.{v} X).map (a ⊴ₗ t)) (shrinkHoms_inverse_map_functor_map f)

/-- The right action on the copy of a morphism with small spaces of morphisms. -/
theorem actionHomLeft_functor_map [MonoidalRightAction A X] {x y : X} (f : x ⟶ y) (a : A) :
    (ShrinkHoms.functor.{v} X).map f ⊵ᵣ a = (ShrinkHoms.functor.{v} X).map (f ⊵ᵣ a) :=
  congrArg (fun t => (ShrinkHoms.functor.{v} X).map (t ⊵ᵣ a)) (shrinkHoms_inverse_map_functor_map f)

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

/-- A left linear functor stays so into the copy of its target with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkLeftLinear [MonoidalLeftAction A X] [MonoidalLeftAction A P]
    [F.LeftLinear A] : (F ⋙ ShrinkHoms.functor.{v} X).LeftLinear A :=
  letI S := ShrinkHoms.functor.{v} X
  TensorCat.leftLinearOfLineator _ (fun a x => S.mapIso (Functor.LeftLinear.μₗIso F a x).symm)
    (fun f x => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δₗ_naturality_left F f x)).trans (S.map_comp _ _)))
    (fun a _ _ f => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δₗ_naturality_right F a f)).trans ((S.map_comp _ _).trans
        (congrArg (_ ≫ ·) (actionHomRight_functor_map a _).symm))))
    (fun a b x => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δₗ_associativity F a b x)).trans ((S.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((S.map_comp _ _).trans
          (congrArg (_ ≫ ·) (actionHomRight_functor_map a _).symm))))))
    fun x => (S.map_comp _ _).symm.trans (congrArg S.map (δₗ_unitality_hom F x))

/-- A right linear functor stays so into the copy of its target with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkRightLinear [MonoidalRightAction A X] [MonoidalRightAction A P]
    [F.RightLinear A] : (F ⋙ ShrinkHoms.functor.{v} X).RightLinear A :=
  letI S := ShrinkHoms.functor.{v} X
  TensorCat.rightLinearOfLineator _ (fun x a => S.mapIso (Functor.RightLinear.μᵣIso F x a).symm)
    (fun x _ _ f => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δᵣ_naturality_right F x f)).trans (S.map_comp _ _)))
    (fun f a => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δᵣ_naturality_left F f a)).trans ((S.map_comp _ _).trans
        (congrArg (_ ≫ ·) (actionHomLeft_functor_map _ a).symm))))
    (fun x a b => (S.map_comp _ _).symm.trans
      ((congrArg S.map (δᵣ_associativity F x a b)).trans ((S.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((S.map_comp _ _).trans
          (congrArg (_ ≫ ·) (actionHomLeft_functor_map _ b).symm))))))
    fun x => (S.map_comp _ _).symm.trans (congrArg S.map (δᵣ_unitality_hom F x))

end Shrink

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction D P] [MonoidalRightAction E P] [BimoduleCategory k D E P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction C L] [MonoidalRightAction E L] [BimoduleCategory k C E L]
  (T : Canon.BimoduleBalancedFunctor k C D E M P L) (hT : IsCocontinuousBilinear k T.toFunctor)

/-- At an object of the second variable a balanced functor is a module functor of the first. -/
noncomputable def curryObj (x : P) : Canon.CocontinuousModuleFunctor k C M L :=
  letI := BimoduleBalanced.leftLinear T x
  .of (T.toFunctor.flip.obj x) (hT.cocontinuousLinear_right x)

/-- The functor from the second variable to module functors of the first. -/
noncomputable def curry : P ⥤ Canon.CocontinuousModuleFunctor k C M L where
  obj := curryObj T hT
  map f := homMk (T.toFunctor.flip.map f) fun c m => (T.leftIso_naturality_right c m f).symm
  map_id x := hom_ext fun m => (T.toFunctor.obj m).map_id x
  map_comp f g := hom_ext fun m => (T.toFunctor.obj m).map_comp f g

/-- The components of the functor to module functors. -/
theorem app_curry_map [LocallySmall.{v} (Canon.CocontinuousModuleFunctor k C M L)] {x y : P}
    (f : x ⟶ y) (m : M) :
    app ((ShrinkHoms.inverse.{v} _).map ((curry T hT ⋙ ShrinkHoms.functor.{v} _).map f)) m =
      (T.toFunctor.obj m).map f :=
  app_congr (shrinkHoms_inverse_map_functor_map ((curry T hT).map f)) m

/-- The functor to module functors is linear and cocontinuous. -/
theorem isCocontinuousLinear_curry [HasColimitsOfSize.{v, v} L]
    [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
    [LocallySmall.{v} (Canon.CocontinuousModuleFunctor k C M L)] [IsBilinearAction k C L] :
    IsCocontinuousLinear k (curry T hT ⋙ ShrinkHoms.functor.{v} _) where
  additive := ⟨fun {x y f g} => shrink_hom_ext fun m => by
    have := (hT.cocontinuousLinear_left m).additive
    rw [app_inverse_map_add, app_curry_map, app_curry_map, app_curry_map]
    exact (T.toFunctor.obj m).map_add⟩
  linear := ⟨fun f r => shrink_hom_ext fun m => by
    have := (hT.cocontinuousLinear_left m).linear
    rw [app_inverse_map_smul, app_curry_map, app_curry_map]
    exact (T.toFunctor.obj m).map_smul r f⟩
  preservesColimits := preservesColimitsOfSize_of_evaluation _ fun m =>
    have := (hT.cocontinuousLinear_left m).preservesColimits
    preservesColimits_of_natIso (NatIso.ofComponents (fun x => Iso.refl ((T.toFunctor.obj m).obj x))
      fun f => (Category.comp_id _).trans
        ((app_curry_map T hT f m).symm.trans (Category.id_comp _).symm))

variable [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]

/-- The balancing as an isomorphism of module functors. -/
noncomputable def curryLeftIso (d : D) (x : P) :
    curryObj T hT (d ⊙ₗ x) ≅ d ⊙ₗ curryObj T hT x :=
  isoMk (NatIso.ofComponents (fun m => (T.balance m d x).symm) fun f =>
    (CommSq.vert_inv ⟨T.balance_naturality_left f d x⟩).w) fun c m => by
    change (T.leftIso c m (d ⊙ₗ x)).hom ≫ (T.balance (c ⊙ₗ m) d x).inv =
      c ⊴ₗ (T.balance m d x).inv ≫ (T.leftIso c (m ⊙ᵣ d) x).hom ≫
        (T.toFunctor.map (BimoduleCategory.middle k c m d).inv).app x
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← T.leftIso_balance,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]

/-- The outer right action as an isomorphism of module functors. -/
noncomputable def curryRightIso (x : P) (e : E) :
    curryObj T hT (x ⊙ᵣ e) ≅ curryObj T hT x ⊙ᵣ e :=
  isoMk (NatIso.ofComponents (fun m => (T.rightIso m x e).symm) fun f =>
    (CommSq.vert_inv ⟨T.rightIso_naturality_left f x e⟩).w) fun c m => by
    change (T.leftIso c m (x ⊙ᵣ e)).hom ≫ (T.rightIso (c ⊙ₗ m) x e).inv =
      c ⊴ₗ (T.rightIso m x e).inv ≫
        (BimoduleCategory.middle k c ((T.toFunctor.obj m).obj x) e).inv ≫
          (T.leftIso c m x).hom ⊵ᵣ e
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, T.leftIso_rightIso,
      Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]

/-- The balancing makes the functor to module functors linear over `D`. -/
@[instance_reducible]
noncomputable def curryLeftLinear : (curry T hT).LeftLinear D :=
  TensorCat.leftLinearOfLineator _ (curryLeftIso T hT)
    (fun f x => hom_ext fun m => (CommSq.vert_inv ⟨T.balance_naturality_middle m f x⟩).w)
    (fun d _ _ f => hom_ext fun m => (CommSq.vert_inv ⟨T.balance_naturality_right m d f⟩).w)
    (fun d d' x => hom_ext fun m => by
      change (T.balance m (d ⊗ d') x).inv ≫ (T.toFunctor.map (αᵣ m d d').hom).app x =
        (T.toFunctor.obj m).map (αₗ d d' x).hom ≫ (T.balance m d (d' ⊙ₗ x)).inv ≫
          (T.balance (m ⊙ᵣ d) d' x).inv
      rw [Iso.inv_comp_eq, reassoc_of% (T.pentagon m d d' x)]
      simp)
    fun x => hom_ext fun m => (Iso.inv_comp_eq _).2 (T.triangle m x).symm

/-- The outer right action makes the functor to module functors linear over `E`. -/
@[instance_reducible]
noncomputable def curryRightLinear : (curry T hT).RightLinear E :=
  TensorCat.rightLinearOfLineator _ (curryRightIso T hT)
    (fun x _ _ f => hom_ext fun m => (CommSq.vert_inv ⟨T.rightIso_naturality_right m x f⟩).w)
    (fun f e => hom_ext fun m => (CommSq.vert_inv ⟨T.rightIso_naturality_middle m f e⟩).w)
    (fun x e e' => hom_ext fun m =>
      letI := BimoduleBalanced.rightLinear T m
      Functor.OplaxRightLinear.δᵣ_associativity (T.toFunctor.obj m) x e e')
    fun x => hom_ext fun m => (Iso.inv_comp_eq _).2 (T.rightIso_unit m x).symm

section Bimodule

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction

variable [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [LocallySmall.{v} (Canon.CocontinuousModuleFunctor k C M L)] [IsBilinearAction k C L]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]

/-- **Currying.**  A balanced functor of bimodule categories, cocontinuous in each variable, as a
functor of bimodule categories from the second variable to module functors of the first. -/
noncomputable def curryFunctor : BimoduleFunctor k D E P
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C M L)) where
  toFunctor := curry T hT ⋙ ShrinkHoms.functor.{v} _
  rightExactLinear := IsCocontinuousLinear.isRightExactLinear k (isCocontinuousLinear_curry T hT)
  leftLinear :=
    letI := curryLeftLinear T hT
    shrinkLeftLinear (curry T hT)
  rightLinear :=
    letI := curryRightLinear T hT
    shrinkRightLinear (curry T hT)
  μ_middle d x e := shrink_hom_ext fun m => by
    let _ := curryLeftLinear T hT
    let _ := curryRightLinear T hT
    let _ := shrinkLeftLinear (A := D) (curry T hT)
    let _ := shrinkRightLinear (A := E) (curry T hT)
    have hl (x : P) : (ShrinkHoms.inverse.{v} _).map
        (μₗ (curry T hT ⋙ ShrinkHoms.functor.{v} _) d x) = (curryLeftIso T hT d x).inv :=
      shrinkHoms_inverse_map_functor_map _
    have hr (x : P) : (ShrinkHoms.inverse.{v} _).map
        (μᵣ (curry T hT ⋙ ShrinkHoms.functor.{v} _) x e) = (curryRightIso T hT x e).inv :=
      shrinkHoms_inverse_map_functor_map _
    have hm : (ShrinkHoms.inverse.{v} _).map (BimoduleCategory.middle k d
        ((curry T hT ⋙ ShrinkHoms.functor.{v} _).obj x) e).hom =
          (middleIso d (curryObj T hT x) e).hom :=
      shrinkHoms_inverse_map_functor_map _
    have hc : (ShrinkHoms.inverse.{v} _).map ((curry T hT ⋙ ShrinkHoms.functor.{v} _).map
        (BimoduleCategory.middle k d x e).hom) =
          (curry T hT).map (BimoduleCategory.middle k d x e).hom :=
      shrinkHoms_inverse_map_functor_map _
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_actionHomRight, hl, hl, hr, hr, hm,
      hc]
    change (T.balance m d x).hom ⊵ᵣ e ≫ (T.rightIso m (d ⊙ₗ x) e).hom ≫
        (T.toFunctor.obj m).map (BimoduleCategory.middle k d x e).hom =
      𝟙 _ ≫ (T.rightIso (m ⊙ᵣ d) x e).hom ≫ (T.balance m d (x ⊙ᵣ e)).hom
    rw [reassoc_of% (T.rightIso_balance m d x e)]
    simp [← Functor.map_comp]

/-- The curried functor is centred if the balanced functor carries the centred structures. -/
theorem isCentered_curryFunctor {Z : Type*} [Category Z] [MonoidalCategory Z]
    {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
    {H : Z ⥤ DrinfeldCenter E} [H.Monoidal] {η : CenteredStructure k F G M}
    {η' : CenteredStructure k G H P} {θ : CenteredStructure k F H L}
    (h : T.CarriesCentering η η' θ) :
    (curryFunctor T hT).IsCentered η' (centredStructure η θ) := by
  refine fun a x => shrink_hom_ext fun m => ?_
  have hl : (ShrinkHoms.inverse.{v} _).map (μₗ (curryFunctor T hT).toFunctor (G.obj a).1 x) =
      (curryLeftIso T hT (G.obj a).1 x).inv :=
    shrinkHoms_inverse_map_functor_map _
  have hr : (ShrinkHoms.inverse.{v} _).map (μᵣ (curryFunctor T hT).toFunctor x (H.obj a).1) =
      (curryRightIso T hT x (H.obj a).1).inv :=
    shrinkHoms_inverse_map_functor_map _
  have hc : (ShrinkHoms.inverse.{v} _).map ((curryFunctor T hT).toFunctor.map (η'.iso a x).hom) =
      (curry T hT).map (η'.iso a x).hom :=
    shrinkHoms_inverse_map_functor_map _
  have hs : (ShrinkHoms.inverse.{v} _).map
      ((centredStructure η θ).iso a ((curryFunctor T hT).toFunctor.obj x)).hom =
        (centringIso η θ a (curryObj T hT x)).hom :=
    shrinkHoms_inverse_map_functor_map _
  rw [Functor.map_comp, Functor.map_comp, hl, hr, hc, hs]
  change (T.balance m (G.obj a).1 x).hom ≫ (T.toFunctor.obj m).map (η'.iso a x).hom =
    (centringApp η θ a (curryObj T hT x) m).hom ≫ (T.rightIso m x (H.obj a).1).hom
  have h1 : (T.leftIso (F.obj a).1 m x).hom ≫ (T.toFunctor.map (η.iso a m).hom).app x ≫
      (centringApp η θ a (curryObj T hT x) m).hom =
        (θ.iso a ((T.toFunctor.obj m).obj x)).hom :=
    μ_map_centringApp η θ a (curryObj T hT x) m
  refine (cancel_epi ((T.leftIso (F.obj a).1 m x).hom ≫
    (T.toFunctor.map (η.iso a m).hom).app x)).1 ?_
  exact (Category.assoc _ _ _).trans ((h a m x).symm.trans ((congrArg (· ≫ _)
    (h1.symm.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)))

end Bimodule

end Published3.Links.CurriedBalanced
