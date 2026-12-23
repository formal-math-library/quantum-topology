/-
Ind-objects of a linear category form a linear category.
-/
import Canon.Lemmas.FoamCategories.Indization.Preadditive
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Ind-objects of a linear category

A scalar acts on the group presheaf of an ind-object through the representing objects, naturally
in the ind-object.  So the ind-objects of a linear category form a linear category and
`Ind.yoneda` is linear.

## Main results

* `FoamCat.Indization.linear`: the linear structure.
* `FoamCat.Indization.yoneda_linear`: the embedding is linear.
-/

noncomputable section

universe v u

open CategoryTheory

namespace FoamCat.Indization

attribute [local instance] preadditive

variable {k : Type*} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- The action of a scalar on the group presheaf of an ind-object. -/
def scalarApp (c : k) (X : Ind A) : groupPresheaf X ⟶ groupPresheaf X where
  app W := (groupPresheaf X).map (c • 𝟙 W.unop).op
  naturality W W' g := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Quiver.Hom.unop_inj (by simp))

/-- The endomorphism of an ind-object by a scalar. -/
def scalarHom (c : k) (X : Ind A) : X ⟶ X :=
  toGroupPresheavesFullyFaithful.preimage (X := X) (Y := X) (scalarApp c X)

/-- The endomorphism by a scalar acts through the representing objects. -/
theorem toGroupPresheaves_map_scalarHom (c : k) (X : Ind A) :
    toGroupPresheaves.map (scalarHom c X) = scalarApp c X :=
  toGroupPresheavesFullyFaithful.map_preimage _

/-- A map of ind-objects is the endomorphism by `c` if it is so on the group presheaf. -/
theorem scalarHom_eq (c : k) {X : Ind A} (f : X ⟶ X)
    (h : ∀ W x, (toGroupPresheaves.map f).app W x =
      (groupPresheaf X).map (c • 𝟙 W.unop).op x) : scalarHom c X = f :=
  toGroupPresheavesFullyFaithful.map_injective <| (toGroupPresheaves_map_scalarHom c X).trans <|
    NatTrans.ext <| funext fun W => AddCommGrpCat.ext fun x => (h W x).symm

/-- The endomorphism by a scalar, applied. -/
theorem scalarHom_apply (c : k) (X : Ind A) (W : Aᵒᵖ) (x : (groupPresheaf X).obj W) :
    (toGroupPresheaves.map (scalarHom c X)).app W x = (groupPresheaf X).map (c • 𝟙 W.unop).op x := by
  rw [toGroupPresheaves_map_scalarHom]
  rfl

/-- The endomorphisms by a scalar commute with all maps. -/
theorem scalarHom_naturality (c : k) {X Y : Ind A} (f : X ⟶ Y) :
    f ≫ scalarHom c Y = scalarHom c X ≫ f := by
  refine toGroupPresheavesFullyFaithful.map_injective ?_
  rw [toGroupPresheaves.map_comp, toGroupPresheaves.map_comp]
  refine (congrArg (toGroupPresheaves.map f ≫ ·) (toGroupPresheaves_map_scalarHom c Y)).trans
    (Eq.trans ?_ (congrArg (· ≫ toGroupPresheaves.map f) (toGroupPresheaves_map_scalarHom c X)).symm)
  exact NatTrans.ext (funext fun W =>
    ((toGroupPresheaves.map f).naturality (c • 𝟙 W.unop).op).symm)

/-- Scalars act on ind-objects through natural endomorphisms. -/
def scalars : k →+* CatCenter (Ind A) where
  toFun c :=
    { app := scalarHom c
      naturality := fun X Y f => scalarHom_naturality c f }
  map_one' := NatTrans.ext <| funext fun X => scalarHom_eq _ _ fun W x => by
    rw [one_smul, op_id]
    change (toGroupPresheaves.map (𝟙 X)).app W x = _
    rw [toGroupPresheaves.map_id, (groupPresheaf X).map_id]
    rfl
  map_mul' c d := NatTrans.ext <| funext fun X => scalarHom_eq _ _ fun W x => by
    change (toGroupPresheaves.map (scalarHom d X ≫ scalarHom c X)).app W x = _
    rw [toGroupPresheaves.map_comp]
    change (toGroupPresheaves.map (scalarHom c X)).app W
      ((toGroupPresheaves.map (scalarHom d X)).app W x) = _
    refine (congrArg _ (scalarHom_apply d X W x)).trans ((scalarHom_apply c X W _).trans ?_)
    refine (ConcreteCategory.congr_hom ((groupPresheaf X).map_comp _ _) x).symm.trans ?_
    exact congrArg (fun e => (groupPresheaf X).map e x)
      (Quiver.Hom.unop_inj (by simp [smul_smul, mul_comm]))
  map_zero' := NatTrans.ext <| funext fun X => scalarHom_eq _ _ fun W x => by
    have : (toGroupPresheaves (A := A)).Additive :=
      toGroupPresheavesFullyFaithful.additive_ofFullyFaithful
    change (toGroupPresheaves.map (0 : X ⟶ X)).app W x = _
    rw [toGroupPresheaves.map_zero, zero_smul]
    have h := groupPresheaf_map_add X (0 : W.unop ⟶ W.unop) 0 x
    rw [add_zero, left_eq_add] at h
    exact h.symm
  map_add' c d := NatTrans.ext <| funext fun X => scalarHom_eq _ _ fun W x => by
    have : (toGroupPresheaves (A := A)).Additive :=
      toGroupPresheavesFullyFaithful.additive_ofFullyFaithful
    change (toGroupPresheaves.map (scalarHom c X + scalarHom d X)).app W x = _
    rw [toGroupPresheaves.map_add, add_smul]
    exact (congrArg₂ (· + ·) (scalarHom_apply c X W x) (scalarHom_apply d X W x)).trans
      (groupPresheaf_map_add X (c • 𝟙 W.unop) (d • 𝟙 W.unop) x).symm

/-- Ind-objects of a `k`-linear category form a `k`-linear category. -/
@[instance_reducible]
def linear : Linear k (Ind A) :=
  Linear.ofRingMorphism scalars

attribute [local instance] linear

/-- The embedding of a linear category into its ind-objects is linear. -/
theorem yoneda_linear : (Ind.yoneda (C := A)).Linear k where
  map_smul {a b} f c := by
    suffices h : scalarHom c (Ind.yoneda.obj a) = Ind.yoneda.map (c • 𝟙 a) by
      change _ = scalarHom c (Ind.yoneda.obj a) ≫ Ind.yoneda.map f
      rw [h, ← Functor.map_comp, Linear.smul_comp, Category.id_comp]
    obtain ⟨g, hg⟩ := (Ind.yoneda (C := A)).map_surjective (scalarHom c (Ind.yoneda.obj a))
    suffices hga : g = c • 𝟙 a by rw [← hg, hga]
    refine (Ind.yoneda (C := A)).map_injective (hg.trans ?_)
    refine scalarHom_eq _ _ fun W x => ?_
    let e : CategoryTheory.yoneda.obj a ≅
        groupPresheaf (Ind.yoneda.obj a) ⋙ forget AddCommGrpCat.{v} :=
      (Ind.yonedaCompInclusion.app a).symm ≪≫ (groupPresheafForgetIso _).symm
    have nat : e.hom ≫ (groupPresheafForgetIso _).hom ≫
        (Ind.inclusion A).map (Ind.yoneda.map (c • 𝟙 a)) ≫ (groupPresheafForgetIso _).inv =
        CategoryTheory.yoneda.map (c • 𝟙 a) ≫ e.hom := by
      have := Ind.yonedaCompInclusion.inv.naturality (c • 𝟙 a)
      simp only [Functor.comp_map] at this
      simp [e, reassoc_of% this]
    obtain ⟨y, rfl⟩ : ∃ y : W.unop ⟶ a, e.hom.app W y = x :=
      ⟨e.inv.app W x, ConcreteCategory.congr_hom (e.inv_hom_id_app W) x⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app nat W) y).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (e.hom.naturality (c • 𝟙 W.unop).op) y)
    exact congrArg (e.hom.app W) (show y ≫ (c • 𝟙 a) = (c • 𝟙 W.unop) ≫ y by simp)

end FoamCat.Indization
