import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Ind-objects of a preadditive category

For a preadditive category `A`, an ind-object is the presheaf of sets of a presheaf of abelian
groups, the colimit of the representable ones, and every map of ind-objects respects the addition.
So `Ind A` is preadditive and `Ind.yoneda` is additive, whatever the size of `A`.

## Main results

* `FoamCat.Indization.preadditive`: the preadditive structure.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.Indization

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The presheaf of abelian groups of an ind-object. -/
def groupPresheaf (X : Ind A) : Aᵒᵖ ⥤ AddCommGrpCat.{v} :=
  colimit (X.presentation.F ⋙ preadditiveYoneda)

/-- Its presheaf of sets is the ind-object. -/
def groupPresheafForgetIso (X : Ind A) :
    groupPresheaf X ⋙ forget AddCommGrpCat.{v} ≅ (Ind.inclusion A).obj X :=
  preservesColimitIso ((Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{v})) _ ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) X.presentation.isColimit

/-- The restriction maps of the group presheaf of an ind-object are additive in the map. -/
theorem groupPresheaf_map_add (Y : Ind A) {U W : A} (c d : W ⟶ U)
    (q : (groupPresheaf Y).obj (.op U)) :
    (groupPresheaf Y).map (c + d).op q =
      (groupPresheaf Y).map c.op q + (groupPresheaf Y).map d.op q := by
  let H := Y.presentation.F ⋙ preadditiveYoneda
  obtain ⟨j, e, he⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    ((evaluation Aᵒᵖ AddCommGrpCat.{v}).obj (.op U) ⋙
      forget AddCommGrpCat.{v}) (colimit.isColimit H)) q
  have hq : ∀ c : W ⟶ U,
      (groupPresheaf Y).map c.op q = (colimit.ι H j).app (.op W) (c ≫ e) := by
    intro c
    rw [← he]
    exact (ConcreteCategory.congr_hom ((colimit.ι H j).naturality c.op) e).symm
  refine ((hq _).trans ?_).trans (congrArg₂ (· + ·) (hq c) (hq d)).symm
  exact (congrArg _ (Preadditive.add_comp _ _ _ c d e)).trans (map_add _ _ _)

/-- A map of the presheaves of sets of two ind-objects respects the addition. -/
theorem map_add_of_natTrans {X Y : Ind A}
    (η : groupPresheaf X ⋙ forget AddCommGrpCat.{v} ⟶
      groupPresheaf Y ⋙ forget AddCommGrpCat.{v}) (W : Aᵒᵖ) (x y : (groupPresheaf X).obj W) :
    let h : (groupPresheaf X).obj W → (groupPresheaf Y).obj W := η.app W
    h (x + y) = h x + h y := by
  intro h
  let G := X.presentation.F ⋙ preadditiveYoneda
  let ev := (evaluation Aᵒᵖ AddCommGrpCat.{v}).obj W ⋙ forget AddCommGrpCat.{v}
  obtain ⟨i, a, b, ha, hb⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (isColimitOfPreserves ev (colimit.isColimit G)) x y
  let q : (groupPresheaf Y).obj (.op (X.presentation.F.obj i)) :=
    η.app _ ((colimit.ι G i).app (.op (X.presentation.F.obj i)) (𝟙 _))
  have hη : ∀ c : W.unop ⟶ X.presentation.F.obj i,
      h ((colimit.ι G i).app W c) = (groupPresheaf Y).map c.op q := by
    intro c
    have h1 := ConcreteCategory.congr_hom ((colimit.ι G i).naturality c.op)
      (𝟙 (X.presentation.F.obj i))
    have h2 := ConcreteCategory.congr_hom (η.naturality c.op)
      ((colimit.ι G i).app (.op (X.presentation.F.obj i)) (𝟙 _))
    refine Eq.trans (congrArg (η.app W) ?_) h2
    refine Eq.trans ?_ h1
    exact congrArg ((colimit.ι G i).app W) (Category.comp_id c).symm
  subst ha hb
  change h ((colimit.ι G i).app W a + (colimit.ι G i).app W b) =
    h ((colimit.ι G i).app W a) + h ((colimit.ι G i).app W b)
  rw [← map_add]
  exact (hη _).trans ((groupPresheaf_map_add Y a b q).trans
    (congrArg₂ (· + ·) (hη a) (hη b)).symm)

/-- Ind-objects as presheaves of abelian groups. -/
def toGroupPresheaves : Ind A ⥤ Aᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj := groupPresheaf
  map {X Y} f :=
    let η := (groupPresheafForgetIso X).hom ≫ (Ind.inclusion A).map f ≫
      (groupPresheafForgetIso Y).inv
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk' (η.app W) (map_add_of_natTrans η W))
      naturality := fun _ _ g => AddCommGrpCat.ext fun x =>
        ConcreteCategory.congr_hom (η.naturality g) x }
  map_id X := NatTrans.ext <| funext fun W => AddCommGrpCat.ext fun x => by
    change ((groupPresheafForgetIso X).hom ≫ (Ind.inclusion A).map (𝟙 X) ≫
      (groupPresheafForgetIso X).inv).app W x = x
    simp
  map_comp {X Y Z} f g := NatTrans.ext <| funext fun W => AddCommGrpCat.ext fun x => by
    change ((groupPresheafForgetIso X).hom ≫ (Ind.inclusion A).map (f ≫ g) ≫
      (groupPresheafForgetIso Z).inv).app W x =
      (((groupPresheafForgetIso X).hom ≫ (Ind.inclusion A).map f ≫
        (groupPresheafForgetIso Y).inv) ≫ (groupPresheafForgetIso Y).hom ≫
          (Ind.inclusion A).map g ≫ (groupPresheafForgetIso Z).inv).app W x
    simp

/-- Maps of ind-objects are all maps of their presheaves of abelian groups. -/
def toGroupPresheavesFullyFaithful : (toGroupPresheaves (A := A)).FullyFaithful where
  preimage {X Y} ψ := Ind.inclusion.fullyFaithful.preimage ((groupPresheafForgetIso X).inv ≫
    Functor.whiskerRight ψ (forget AddCommGrpCat.{v}) ≫ (groupPresheafForgetIso Y).hom)
  map_preimage {X Y} ψ := NatTrans.ext <| funext fun W => AddCommGrpCat.ext fun x => by
    obtain ⟨φ, rfl⟩ : ∃ φ : groupPresheaf X ⟶ groupPresheaf Y, φ = ψ := ⟨ψ, rfl⟩
    change ((groupPresheafForgetIso X).hom ≫ (Ind.inclusion A).map
      (Ind.inclusion.fullyFaithful.preimage _) ≫ (groupPresheafForgetIso Y).inv).app W x = _
    rw [Functor.FullyFaithful.map_preimage]
    have cancel : ∀ w : groupPresheaf X ⋙ forget AddCommGrpCat.{v} ⟶
        groupPresheaf Y ⋙ forget AddCommGrpCat.{v}, (groupPresheafForgetIso X).hom ≫
          ((groupPresheafForgetIso X).inv ≫ w ≫ (groupPresheafForgetIso Y).hom) ≫
            (groupPresheafForgetIso Y).inv = w := fun w => by simp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (cancel (Functor.whiskerRight φ _)) W) x
  preimage_map {X Y} f := by
    refine Ind.inclusion.fullyFaithful.map_injective ?_
    rw [Functor.FullyFaithful.map_preimage]
    change (groupPresheafForgetIso X).inv ≫ ((groupPresheafForgetIso X).hom ≫
      (Ind.inclusion A).map f ≫ (groupPresheafForgetIso Y).inv) ≫
        (groupPresheafForgetIso Y).hom = _
    simp

/-- Ind-objects of a preadditive category form a preadditive category. -/
@[instance_reducible]
def preadditive : Preadditive (Ind A) := .ofFullyFaithful toGroupPresheavesFullyFaithful

attribute [local instance] preadditive

/-- The embedding of a preadditive category into its ind-objects is additive. -/
theorem yoneda_additive : (Ind.yoneda (C := A)).Additive where
  map_add {a b} f g := by
    have : (toGroupPresheaves (A := A)).Additive :=
      toGroupPresheavesFullyFaithful.additive_ofFullyFaithful
    refine toGroupPresheavesFullyFaithful.map_injective ?_
    rw [toGroupPresheaves.map_add]
    refine NatTrans.ext <| funext fun W => AddCommGrpCat.ext fun x => ?_
    let e (c : A) : CategoryTheory.yoneda.obj c ≅
        groupPresheaf (Ind.yoneda.obj c) ⋙ forget AddCommGrpCat.{v} :=
      (Ind.yonedaCompInclusion.app c).symm ≪≫ (groupPresheafForgetIso _).symm
    let q : (groupPresheaf (Ind.yoneda.obj b)).obj (.op b) := (e b).hom.app (.op b) (𝟙 b)
    obtain ⟨c, rfl⟩ : ∃ c : W.unop ⟶ a, (e a).hom.app W c = x :=
      ⟨(e a).inv.app W x, ConcreteCategory.congr_hom ((e a).inv_hom_id_app W) x⟩
    have key : ∀ h : a ⟶ b, (toGroupPresheaves.map (Ind.yoneda.map h)).app W
        ((e a).hom.app W c) = (groupPresheaf (Ind.yoneda.obj b)).map (c ≫ h).op q := by
      intro h
      have nat : (e a).hom ≫ (groupPresheafForgetIso _).hom ≫
          (Ind.inclusion A).map (Ind.yoneda.map h) ≫ (groupPresheafForgetIso _).inv =
          CategoryTheory.yoneda.map h ≫ (e b).hom := by
        have := Ind.yonedaCompInclusion.inv.naturality h
        simp only [Functor.comp_map] at this
        simp [e, reassoc_of% this]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app nat W) c).trans ?_
      have h2 := ConcreteCategory.congr_hom ((e b).hom.naturality (c ≫ h).op) (𝟙 b)
      refine Eq.trans ?_ h2
      exact congrArg ((e b).hom.app W) (Category.comp_id _).symm
    refine ((key _).trans ?_).trans (congrArg₂ (· + ·) (key f) (key g)).symm
    rw [Preadditive.comp_add]
    exact groupPresheaf_map_add _ _ _ q

end FoamCat.Indization
