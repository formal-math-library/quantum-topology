/-
Retracts of the identity of a bimodule category split.
-/
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of the identity of a bimodule category

A bimodule endofunctor `e` of a semisimple finite bimodule category `N` that is a retract of the
identity is the projection to a direct summand: the objects fixed by the idempotent of the
identity that cuts out `e` form a bimodule category through which `e` splits.

* `HigherFusion.fixedObjects`: the objects fixed by an endomorphism of the identity.
* `HigherFusion.fixedBimodCat`: they form a bimodule category.
* `HigherFusion.exists_split_of_retract_id`: the splitting.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {N : FinBimodCat k C D}
  (p : (𝟙 N : N ⟶ N) ⟶ 𝟙 N)

/-- The component of an endomorphism of the identity of a bimodule category. -/
abbrev idEndApp (m : N.carrier) : m ⟶ m :=
  p.1.app m

/-- The objects fixed by an endomorphism of the identity of a bimodule category. -/
def fixedObjects : ObjectProperty N.carrier := fun m => idEndApp p m = 𝟙 m

/-- An endomorphism of the identity is natural. -/
theorem idEndApp_naturality {a b : N.carrier} (f : a ⟶ b) :
    f ≫ idEndApp p b = idEndApp p a ≫ f :=
  p.1.naturality f

/-- An endomorphism of the identity commutes with the left action. -/
theorem idEndApp_actionLeft (c : C.carrier) (m : N.carrier) :
    idEndApp p (c ⊙ₗ m) = c ⊴ₗ idEndApp p m :=
  (((Category.id_comp _).symm.trans (p.2.1 c m)).trans (Category.comp_id _)).symm

/-- An endomorphism of the identity commutes with the right action. -/
theorem idEndApp_actionRight (m : N.carrier) (d : D.carrier) :
    idEndApp p (m ⊙ᵣ d) = idEndApp p m ⊵ᵣ d :=
  (((Category.id_comp _).symm.trans (p.2.2 m d)).trans (Category.comp_id _)).symm

/-- Left translates of fixed objects are fixed. -/
theorem fixedObjects_actionLeft (c : C.carrier) (m : N.carrier) (hm : fixedObjects p m) :
    fixedObjects p (c ⊙ₗ m) := by
  rw [fixedObjects, idEndApp_actionLeft, hm, MonoidalLeftAction.actionHomRight_id]

/-- Right translates of fixed objects are fixed. -/
theorem fixedObjects_actionRight (m : N.carrier) (d : D.carrier) (hm : fixedObjects p m) :
    fixedObjects p (m ⊙ᵣ d) := by
  rw [fixedObjects, idEndApp_actionRight, hm, MonoidalRightAction.id_actionHomLeft]

instance isStableUnderRetracts_fixedObjects : (fixedObjects p).IsStableUnderRetracts where
  of_retract {X Y} h hY := by
    change idEndApp p X = 𝟙 X
    rw [← Category.comp_id (idEndApp p X), ← h.retract, ← Category.assoc,
      ← idEndApp_naturality, Category.assoc, hY, Category.id_comp]

instance isClosedUnderFiniteProducts_fixedObjects :
    (fixedObjects p).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro X ⟨h⟩
    refine h.isLimit.hom_ext fun j => ?_
    rw [← idEndApp_naturality, h.prop_diag_obj j, Category.comp_id]
    exact (Category.id_comp _).symm

/-- The right action on fixed objects. -/
@[instance_reducible]
def fixedRightAction : MonoidalRightAction D.carrier (fixedObjects p).FullSubcategory where
  actionObj m d := ⟨m.obj ⊙ᵣ d, fixedObjects_actionRight p m.obj d m.property⟩
  actionHomLeft f d := ObjectProperty.homMk (f.hom ⊵ᵣ d)
  actionHomRight m _ _ f := ObjectProperty.homMk (m.obj ⊴ᵣ f)
  actionHom g f := ObjectProperty.homMk (g.hom ⊙ᵣₘ f)
  actionAssocIso m d d' := (fixedObjects p).isoMk (αᵣ m.obj d d')
  actionUnitIso m := (fixedObjects p).isoMk (ρᵣ m.obj)
  actionHom_def g f := ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_def g.hom f)
  actionHomRight_id d m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHomRight_id d m.obj)
  id_actionHomLeft d m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.id_actionHomLeft d m.obj)
  actionHom_comp g g' f f' :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_comp g.hom g'.hom f f')
  actionAssocIso_hom_naturality g f f' :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionAssocIso_hom_naturality g.hom f f')
  actionUnitIso_hom_naturality g :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionUnitIso_hom_naturality g.hom)
  actionHomRight_whiskerRight f d m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHomRight_whiskerRight f d m.obj)
  whiskerRight_actionHomLeft d _ _ f m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.whiskerRight_actionHomLeft d f m.obj)
  actionHom_associator d d' d'' m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_associator d d' d'' m.obj)
  actionHom_leftUnitor d m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_leftUnitor d m.obj)
  actionHom_rightUnitor d m :=
    ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_rightUnitor d m.obj)

instance fixedLeftActionInst : MonoidalLeftAction C.carrier (fixedObjects p).FullSubcategory :=
  fullSubcategoryLeftAction (fixedObjects p) (fixedObjects_actionLeft p)

instance fixedRightActionInst : MonoidalRightAction D.carrier (fixedObjects p).FullSubcategory :=
  fixedRightAction p

instance fixedBimoduleCategory :
    BimoduleCategory C.carrier D.carrier (fixedObjects p).FullSubcategory where
  middleAssocIso c m d :=
    (fixedObjects p).isoMk (BimoduleCategory.middleAssocIso c m.obj d)
  middleAssocIso_hom_naturality f g h :=
    ObjectProperty.hom_ext _ (BimoduleCategory.middleAssocIso_hom_naturality f g.hom h)
  pentagon_left c c' m d :=
    ObjectProperty.hom_ext _ (BimoduleCategory.pentagon_left c c' m.obj d)
  pentagon_right c m d d' :=
    ObjectProperty.hom_ext _ (BimoduleCategory.pentagon_right c m.obj d d')
  triangle_left m d :=
    ObjectProperty.hom_ext _ (BimoduleCategory.triangle_left m.obj d)
  triangle_right c m :=
    ObjectProperty.hom_ext _ (BimoduleCategory.triangle_right c m.obj)

variable [IsSemisimple N.carrier]

/-- The fixed objects form a semisimple category. -/
theorem isSemisimple_fixedObjects : IsSemisimple (fixedObjects p).FullSubcategory :=
  SemisimpleAbelian.isSemisimple_fullSubcategory k (fixedObjects p)

/-- The fixed objects form a finite abelian category. -/
theorem isFiniteAbelian_fixedObjects : IsFiniteAbelian k (fixedObjects p).FullSubcategory :=
  SemisimpleAbelian.isFiniteAbelian_fullSubcategory k (fixedObjects p)

/-- An additive linear functor out of the fixed objects is right exact linear. -/
theorem isRightExactLinear_of_fixedObjects {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear k B] [IsLocallyFinite k B] (F : (fixedObjects p).FullSubcategory ⥤ B) [F.Additive]
    [F.Linear k] : IsRightExactLinear k F :=
  have := isFiniteAbelian_fixedObjects p
  have := isSemisimple_fixedObjects p
  ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F⟩

omit [IsSemisimple N.carrier] in
/-- An additive linear functor into the fixed objects is right exact linear when its composite
with the inclusion is. -/
theorem isRightExactLinear_toFixedObjects {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {F : A ⥤ (fixedObjects p).FullSubcategory}
    (h : IsRightExactLinear k (F ⋙ (fixedObjects p).ι)) : IsRightExactLinear k F := by
  obtain ⟨hadd, hlin, hcol⟩ := h
  exact ⟨⟨fun {_ _ f f'} => ObjectProperty.hom_ext _ (hadd.map_add (f := f) (g := f'))⟩,
    ⟨fun f r => ObjectProperty.hom_ext _ (hlin.map_smul f r)⟩,
    preservesFiniteColimits_of_reflects_of_preserves F (fixedObjects p).ι⟩

/-- The bimodule category of the fixed objects. -/
abbrev fixedBimodCat : FinBimodCat k C D where
  carrier := (fixedObjects p).FullSubcategory
  isFiniteAbelian := isFiniteAbelian_fixedObjects p
  leftAction_bilinear :=
    ⟨fun c => isRightExactLinear_toFixedObjects p
        ((isRightExactLinear_of_fixedObjects p (fixedObjects p).ι).comp
          (N.leftAction_bilinear.1 c)),
      fun m => isRightExactLinear_toFixedObjects p (N.leftAction_bilinear.2 m.obj)⟩
  rightAction_bilinear :=
    ⟨fun d => isRightExactLinear_toFixedObjects p
        ((isRightExactLinear_of_fixedObjects p (fixedObjects p).ι).comp
          (N.rightAction_bilinear.1 d)),
      fun m => isRightExactLinear_toFixedObjects p (N.rightAction_bilinear.2 m.obj)⟩

/-- The inclusion of the fixed objects commutes with the left actions. -/
@[instance_reducible]
def fixedInclLeftLinear : (fixedObjects p).ι.LeftLinear C.carrier where
  μₗ c m := 𝟙 (c ⊙ₗ m.obj)
  δₗ c m := 𝟙 (c ⊙ₗ m.obj)
  μₗ_naturality_left f m := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right c _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity c c' m := by
    change 𝟙 _ ≫ (αₗ c c' m.obj).hom =
      (αₗ c c' m.obj).hom ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ m.obj) ≫ 𝟙 _
    simp
  μₗ_unitality m := by
    change (λₗ m.obj).hom = 𝟙 _ ≫ (λₗ m.obj).hom
    simp
  δₗ_naturality_left f m := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right c _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity c c' m := by
    change 𝟙 _ ≫ (αₗ c c' m.obj).hom =
      (αₗ c c' m.obj).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ m.obj)
    simp
  δₗ_unitality_inv m := by
    change (λₗ m.obj).inv = (λₗ m.obj).inv ≫ 𝟙 _
    simp
  μₗ_comp_δₗ c m := Category.id_comp _
  δₗ_comp_μₗ c m := Category.id_comp _

/-- The inclusion of the fixed objects commutes with the right actions. -/
@[instance_reducible]
def fixedInclRightLinear : (fixedObjects p).ι.RightLinear D.carrier where
  μᵣ m d := 𝟙 (m.obj ⊙ᵣ d)
  δᵣ m d := 𝟙 (m.obj ⊙ᵣ d)
  μᵣ_naturality_left f m := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_naturality_right m _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_associativity m d d' := by
    change 𝟙 _ ≫ (αᵣ m.obj d d').hom =
      (αᵣ m.obj d d').hom ≫ 𝟙 (m.obj ⊙ᵣ d) ⊵ᵣ d' ≫ 𝟙 _
    simp
  μᵣ_unitality m := by
    change (ρᵣ m.obj).hom = 𝟙 _ ≫ (ρᵣ m.obj).hom
    simp
  δᵣ_naturality_left f m := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_naturality_right m _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_associativity m d d' := by
    change 𝟙 _ ≫ (αᵣ m.obj d d').hom =
      (αᵣ m.obj d d').hom ≫ 𝟙 _ ≫ 𝟙 (m.obj ⊙ᵣ d) ⊵ᵣ d'
    simp
  δᵣ_unitality_inv m := by
    change (ρᵣ m.obj).inv = (ρᵣ m.obj).inv ≫ 𝟙 _
    simp
  μᵣ_comp_δᵣ m d := Category.id_comp _
  δᵣ_comp_μᵣ m d := Category.id_comp _

/-- The inclusion of the fixed objects. -/
def fixedIncl : fixedBimodCat p ⟶ N where
  toFunctor := (fixedObjects p).ι
  leftLinear := fixedInclLeftLinear p
  rightLinear := fixedInclRightLinear p
  isRightExactLinear := isRightExactLinear_of_fixedObjects p (fixedObjects p).ι
  middle c m d := by
    change (BimoduleCategory.middleAssocIso c m.obj d).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 (m.obj ⊙ᵣ d) =
      𝟙 _ ≫ 𝟙 (c ⊙ₗ m.obj) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m.obj d).hom
    simp

section Split

variable {e : N ⟶ N} (R : Retract e (𝟙 N))

omit [IsSemisimple N.carrier] in
/-- The values of a retract of the identity are fixed by its idempotent. -/
theorem fixedObjects_retract_obj (m : N.carrier) :
    fixedObjects (R.r ≫ R.i) (e.toFunctor.obj m) := by
  have h : R.i.1.app m ≫ R.r.1.app m = 𝟙 _ := congrArg (fun t => t.1.app m) R.retract
  have : IsSplitMono (R.i.1.app m) := IsSplitMono.mk' ⟨R.r.1.app m, h⟩
  rw [fixedObjects, ← cancel_mono (R.i.1.app m), ← idEndApp_naturality, Category.id_comp]
  change R.i.1.app m ≫ R.r.1.app m ≫ R.i.1.app m = R.i.1.app m
  rw [reassoc_of% h]

/-- The projection to the fixed objects of a retract of the identity. -/
def fixedProj : N ⟶ fixedBimodCat (R.r ≫ R.i) where
  toFunctor := (fixedObjects (R.r ≫ R.i)).lift e.toFunctor (fixedObjects_retract_obj R)
  leftLinear :=
    { μₗ := fun c m => ObjectProperty.homMk (μₗ e.toFunctor c m)
      δₗ := fun c m => ObjectProperty.homMk (δₗ e.toFunctor c m)
      μₗ_naturality_left := fun f m => ObjectProperty.hom_ext _ (μₗ_naturality_left e.toFunctor f m)
      μₗ_naturality_right := fun c _ _ f =>
        ObjectProperty.hom_ext _ (μₗ_naturality_right e.toFunctor c f)
      μₗ_associativity := fun c c' m =>
        ObjectProperty.hom_ext _ (μₗ_associativity e.toFunctor c c' m)
      μₗ_unitality := fun m => ObjectProperty.hom_ext _ (μₗ_unitality e.toFunctor m)
      δₗ_naturality_left := fun f m => ObjectProperty.hom_ext _ (δₗ_naturality_left e.toFunctor f m)
      δₗ_naturality_right := fun c _ _ f =>
        ObjectProperty.hom_ext _ (δₗ_naturality_right e.toFunctor c f)
      δₗ_associativity := fun c c' m =>
        ObjectProperty.hom_ext _ (δₗ_associativity e.toFunctor c c' m)
      δₗ_unitality_inv := fun m => ObjectProperty.hom_ext _ (δₗ_unitality_inv e.toFunctor m)
      μₗ_comp_δₗ := fun c m =>
        ObjectProperty.hom_ext _ (Functor.LeftLinear.μₗ_comp_δₗ (F := e.toFunctor) c m)
      δₗ_comp_μₗ := fun c m =>
        ObjectProperty.hom_ext _ (Functor.LeftLinear.δₗ_comp_μₗ (F := e.toFunctor) c m) }
  rightLinear :=
    { μᵣ := fun m d => ObjectProperty.homMk (μᵣ e.toFunctor m d)
      δᵣ := fun m d => ObjectProperty.homMk (δᵣ e.toFunctor m d)
      μᵣ_naturality_left := fun f m => ObjectProperty.hom_ext _ (μᵣ_naturality_left e.toFunctor f m)
      μᵣ_naturality_right := fun m _ _ f =>
        ObjectProperty.hom_ext _ (μᵣ_naturality_right e.toFunctor m f)
      μᵣ_associativity := fun m d d' =>
        ObjectProperty.hom_ext _ (μᵣ_associativity e.toFunctor m d d')
      μᵣ_unitality := fun m => ObjectProperty.hom_ext _ (μᵣ_unitality e.toFunctor m)
      δᵣ_naturality_left := fun f m => ObjectProperty.hom_ext _ (δᵣ_naturality_left e.toFunctor f m)
      δᵣ_naturality_right := fun m _ _ f =>
        ObjectProperty.hom_ext _ (δᵣ_naturality_right e.toFunctor m f)
      δᵣ_associativity := fun m d d' =>
        ObjectProperty.hom_ext _ (δᵣ_associativity e.toFunctor m d d')
      δᵣ_unitality_inv := fun m => ObjectProperty.hom_ext _ (δᵣ_unitality_inv e.toFunctor m)
      μᵣ_comp_δᵣ := fun m d =>
        ObjectProperty.hom_ext _ (Functor.RightLinear.μᵣ_comp_δᵣ (F := e.toFunctor) m d)
      δᵣ_comp_μᵣ := fun m d =>
        ObjectProperty.hom_ext _ (Functor.RightLinear.δᵣ_comp_μᵣ (F := e.toFunctor) m d) }
  isRightExactLinear := isRightExactLinear_toFixedObjects _ e.isRightExactLinear
  middle c m d := ObjectProperty.hom_ext _ (e.middle c m d)

/-- A retract of the identity is the projection followed by the inclusion. -/
def fixedProjInclIso : fixedProj R ≫ fixedIncl (R.r ≫ R.i) ≅ e where
  hom := ⟨{ app := fun m => 𝟙 (e.toFunctor.obj m)
            naturality := fun _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm },
    fun c m => by
      change (δₗ e.toFunctor c m ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 (e.toFunctor.obj m) = 𝟙 _ ≫ δₗ e.toFunctor c m
      simp,
    fun m d => by
      change (δᵣ e.toFunctor m d ≫ 𝟙 _) ≫ 𝟙 (e.toFunctor.obj m) ⊵ᵣ d = 𝟙 _ ≫ δᵣ e.toFunctor m d
      simp⟩
  inv := ⟨{ app := fun m => 𝟙 (e.toFunctor.obj m)
            naturality := fun _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm },
    fun c m => by
      change δₗ e.toFunctor c m ≫ c ⊴ₗ 𝟙 (e.toFunctor.obj m) = 𝟙 _ ≫ δₗ e.toFunctor c m ≫ 𝟙 _
      simp,
    fun m d => by
      change δᵣ e.toFunctor m d ≫ 𝟙 (e.toFunctor.obj m) ⊵ᵣ d = 𝟙 _ ≫ δᵣ e.toFunctor m d ≫ 𝟙 _
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ => Category.id_comp _))
  inv_hom_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ => Category.id_comp _))

/-- The projection is the identity on the fixed objects. -/
def fixedInclProjIso : fixedIncl (R.r ≫ R.i) ≫ fixedProj R ≅ 𝟙 (fixedBimodCat (R.r ≫ R.i)) :=
  have h₁ : ∀ m, R.i.1.app m ≫ R.r.1.app m = 𝟙 _ := fun m =>
    congrArg (fun t => t.1.app m) R.retract
  { hom :=
      ⟨{ app := fun m => ObjectProperty.homMk (R.i.1.app m.obj)
         naturality := fun _ _ f => ObjectProperty.hom_ext _ (R.i.1.naturality f.hom) },
        fun c m => by
          apply ObjectProperty.hom_ext
          change (e.toFunctor.map (𝟙 _) ≫ δₗ e.toFunctor c m.obj) ≫ c ⊴ₗ R.i.1.app m.obj =
            R.i.1.app (c ⊙ₗ m.obj) ≫ 𝟙 _
          rw [e.toFunctor.map_id, Category.id_comp]
          exact R.i.2.1 c m.obj,
        fun m d => by
          apply ObjectProperty.hom_ext
          change (e.toFunctor.map (𝟙 _) ≫ δᵣ e.toFunctor m.obj d) ≫ R.i.1.app m.obj ⊵ᵣ d =
            R.i.1.app (m.obj ⊙ᵣ d) ≫ 𝟙 _
          rw [e.toFunctor.map_id, Category.id_comp]
          exact R.i.2.2 m.obj d⟩
    inv :=
      ⟨{ app := fun m => ObjectProperty.homMk (R.r.1.app m.obj)
         naturality := fun _ _ f => ObjectProperty.hom_ext _ (R.r.1.naturality f.hom) },
        fun c m => by
          apply ObjectProperty.hom_ext
          change 𝟙 _ ≫ c ⊴ₗ R.r.1.app m.obj =
            R.r.1.app (c ⊙ₗ m.obj) ≫ e.toFunctor.map (𝟙 _) ≫ δₗ e.toFunctor c m.obj
          rw [e.toFunctor.map_id, Category.id_comp (δₗ e.toFunctor c m.obj)]
          exact R.r.2.1 c m.obj,
        fun m d => by
          apply ObjectProperty.hom_ext
          change 𝟙 _ ≫ R.r.1.app m.obj ⊵ᵣ d =
            R.r.1.app (m.obj ⊙ᵣ d) ≫ e.toFunctor.map (𝟙 _) ≫ δᵣ e.toFunctor m.obj d
          rw [e.toFunctor.map_id, Category.id_comp (δᵣ e.toFunctor m.obj d)]
          exact R.r.2.2 m.obj d⟩
    hom_inv_id := BimoduleFunctor.hom_ext
      (NatTrans.ext (funext fun m => ObjectProperty.hom_ext _ (h₁ m.obj)))
    inv_hom_id := BimoduleFunctor.hom_ext
      (NatTrans.ext (funext fun m => ObjectProperty.hom_ext _ m.property)) }

include R in
/-- **Retracts of the identity split.** A retract of the identity of a semisimple bimodule
category factors through a semisimple bimodule category with trivial composite the other way. -/
theorem exists_split_of_retract_id :
    ∃ (N' : FinBimodCat k C D) (_ : IsSemisimple N'.carrier) (i : N' ⟶ N) (q : N ⟶ N'),
      Nonempty (i ≫ q ≅ 𝟙 N') ∧ Nonempty (q ≫ i ≅ e) :=
  ⟨fixedBimodCat (R.r ≫ R.i), isSemisimple_fixedObjects _, fixedIncl _, fixedProj R,
    ⟨fixedInclProjIso R⟩, ⟨fixedProjInclIso R⟩⟩

end Split

end HigherFusion

end
