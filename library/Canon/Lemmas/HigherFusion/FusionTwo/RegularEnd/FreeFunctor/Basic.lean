/-
The pseudofunctor and the comparison of a free module 2-functor.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.InverseSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action

/-!
# Acting on an object

For an object `x` of a module 2-category the pseudofunctor `c ↦ c ▷ x` has the inverse
associativity as comparison with the action.

* `HigherFusion.ModuleTwoCategory.freePseudofunctor`: the pseudofunctor.
* `HigherFusion.ModuleTwoCategory.freeData`: it with the comparison, out of the regular module.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x : M)

/-- The pseudofunctor `c ↦ c ▷ x`. -/
def freePseudofunctor : C ⥤ᵖ M := (Prod.sectL C x).toPseudofunctor.comp A.act

/-- Inserting an object preserves identities strictly. -/
theorem sectL_mapId (c : C) :
    (Prod.sectL C x).toPseudofunctor.mapId c = Iso.refl (𝟙 (c, x)) := rfl

/-- Inserting an object on the composites. -/
theorem sectL_mapComp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    (Prod.sectL C x).toPseudofunctor.mapComp f g =
      Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 x)).symm := rfl

omit [Bicategory.{w₂, v₂} M] in
/-- Reassociation preserves identities strictly. -/
theorem reassoc_mapId (D E G : Type*) [Bicategory D] [Bicategory E] [Bicategory G]
    (p : (D × E) × G) :
    (Prod.reassoc D E G).toPseudofunctor.mapId p = Iso.refl _ := rfl

omit [Bicategory.{w₂, v₂} M] in
/-- Reassociation preserves composites strictly. -/
theorem reassoc_mapComp (D E G : Type*) [Bicategory D] [Bicategory E] [Bicategory G]
    {p q r : (D × E) × G} (f : p ⟶ q) (g : q ⟶ r) :
    (Prod.reassoc D E G).toPseudofunctor.mapComp f g = Iso.refl _ := rfl

@[simp]
theorem freePseudofunctor_map {c d : C} (f : c ⟶ d) :
    (A.freePseudofunctor x).map f = A.actHom f (𝟙 x) := rfl

theorem freePseudofunctor_map₂ {c d : C} {f g : c ⟶ d} (θ : f ⟶ g) :
    (A.freePseudofunctor x).map₂ θ = A.act.map₂ (f := f ×ₘ 𝟙 x) (g := g ×ₘ 𝟙 x) (θ ×ₘ 𝟙 (𝟙 x)) :=
  rfl

theorem freePseudofunctor_mapId (c : C) :
    ((A.freePseudofunctor x).mapId c).hom = (A.act.mapId (c, x)).hom := by
  change A.act.map₂ (𝟙 (𝟙 c ×ₘ 𝟙 x)) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

theorem freePseudofunctor_mapComp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    ((A.freePseudofunctor x).mapComp f g).hom =
      A.act.map₂ (f := (f ≫ g) ×ₘ 𝟙 x) (g := (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x))
          (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 x)).inv) ≫ (A.act.mapComp (f ×ₘ 𝟙 x) (g ×ₘ 𝟙 x)).hom :=
  rfl

/-- The comparison `c ▷ (d ▷ x) ⟶ (c ⊗ d) ▷ x`: the inverse associativity. -/
def freeχ : ((Pseudofunctor.id C).prod (A.freePseudofunctor x)).comp A.act ⟶
    (regular MC).act.comp (A.freePseudofunctor x) where
  app p := A.assoc.inv.app ((p.1, p.2), x)
  naturality f := A.assoc.inv.naturality ((f.1 ×ₘ f.2) ×ₘ 𝟙 x)
  naturality_naturality {_ _ f g} θ :=
    A.assoc.inv.naturality_naturality (f := (f.1 ×ₘ f.2) ×ₘ 𝟙 x) (g := (g.1 ×ₘ g.2) ×ₘ 𝟙 x)
      ((θ.1 ×ₘ θ.2) ×ₘ 𝟙 (𝟙 x))
  naturality_id p := by
    have h : (A.assoc.inv.naturality ((𝟙 p.1 ×ₘ 𝟙 p.2) ×ₘ 𝟙 x)).hom ≫
        A.assoc.inv.app ((p.1, p.2), x) ◁
          (A.act.map₂ ((MC.tensor.mapId p).hom ×ₘ 𝟙 (𝟙 x)) ≫ (A.act.mapId _).hom) =
      (A.act.map₂ ((((Pseudofunctor.id C).prod A.act).map₂ (𝟙 (𝟙 p.1 ×ₘ (𝟙 p.2 ×ₘ 𝟙 x))))) ≫
          A.act.map₂ (𝟙 (𝟙 p.1) ×ₘ (A.act.mapId (p.2, x)).hom) ≫
            (A.act.mapId (p.1, A.actObj p.2 x)).hom) ▷ A.assoc.inv.app ((p.1, p.2), x) ≫
        (λ_ _).hom ≫ (ρ_ _).inv :=
      A.assoc.inv.naturality_id ((p.1, p.2), x)
    change (A.assoc.inv.naturality ((𝟙 p.1 ×ₘ 𝟙 p.2) ×ₘ 𝟙 x)).hom ≫
        A.assoc.inv.app ((p.1, p.2), x) ◁
          (A.act.map₂ ((MC.tensor.mapId p).hom ×ₘ 𝟙 (𝟙 x)) ≫
            ((A.freePseudofunctor x).mapId _).hom) =
      (A.act.map₂ (𝟙 (𝟙 p.1) ×ₘ ((A.freePseudofunctor x).mapId p.2).hom) ≫
            (A.act.mapId (p.1, A.actObj p.2 x)).hom) ▷ A.assoc.inv.app ((p.1, p.2), x) ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    rw [freePseudofunctor_mapId, freePseudofunctor_mapId]
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id] at h
    erw [Category.id_comp] at h
    exact h
  naturality_comp {p q r} f g := by
    let ℓ := (λ_ (𝟙 x)).inv
    let S := (Prod.reassoc C C M).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod A.act).comp A.act)
    let T := (MC.tensor.prod (Pseudofunctor.id M)).comp A.act
    let θ : (((f.1 ≫ g.1) ×ₘ (f.2 ≫ g.2)) ×ₘ 𝟙 x : ((p.1, p.2), x) ⟶ ((r.1, r.2), x)) ⟶
        ((f.1 ≫ g.1) ×ₘ (f.2 ≫ g.2)) ×ₘ (𝟙 x ≫ 𝟙 x) :=
      (𝟙 (f.1 ≫ g.1) ×ₘ 𝟙 (f.2 ≫ g.2)) ×ₘ ℓ
    have hn := A.assoc.inv.naturality_naturality θ
    have h := A.assoc.inv.naturality_comp ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)
    have key : (A.assoc.inv.naturality (((f.1 ≫ g.1) ×ₘ (f.2 ≫ g.2)) ×ₘ 𝟙 x)).hom ≫
          A.assoc.inv.app ((p.1, p.2), x) ◁
            (T.map₂ θ ≫ (T.mapComp ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)).hom) =
        (S.map₂ θ ≫ (S.mapComp ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)).hom) ▷
            A.assoc.inv.app ((r.1, r.2), x) ≫
          (α_ _ _ _).hom ≫ S.map ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ◁
            (A.assoc.inv.naturality ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)).hom ≫ (α_ _ _ _).inv ≫
          (A.assoc.inv.naturality ((f.1 ×ₘ f.2) ×ₘ 𝟙 x)).hom ▷
            T.map ((g.1 ×ₘ g.2) ×ₘ 𝟙 x) ≫ (α_ _ _ _).hom := by
      rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      erw [← reassoc_of% hn, h]
    have eT : (((regular MC).act.comp (A.freePseudofunctor x)).mapComp f g).hom =
        T.map₂ θ ≫ (T.mapComp ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)).hom := by
      change A.act.map₂ (f := MC.tensor.map (f ≫ g) ×ₘ 𝟙 x)
            (g := (MC.tensor.map f ≫ MC.tensor.map g) ×ₘ 𝟙 x)
            ((MC.tensor.mapComp f g).hom ×ₘ 𝟙 (𝟙 x)) ≫
          A.act.map₂ (f := (MC.tensor.map f ≫ MC.tensor.map g) ×ₘ 𝟙 x)
            (g := (MC.tensor.map f ≫ MC.tensor.map g) ×ₘ (𝟙 x ≫ 𝟙 x)) (𝟙 _ ×ₘ ℓ) ≫
          (A.act.mapComp (MC.tensor.map f ×ₘ 𝟙 x) (MC.tensor.map g ×ₘ 𝟙 x)).hom =
        A.act.map₂ (f := MC.tensor.map (f ≫ g) ×ₘ 𝟙 x)
            (g := MC.tensor.map (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x))
            (MC.tensor.map₂ (𝟙 (f ≫ g)) ×ₘ ℓ) ≫
          A.act.map₂ (f := MC.tensor.map (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x))
            (g := (MC.tensor.map f ≫ MC.tensor.map g) ×ₘ (𝟙 x ≫ 𝟙 x))
            ((MC.tensor.mapComp f g).hom ×ₘ 𝟙 (𝟙 x ≫ 𝟙 x)) ≫
          (A.act.mapComp (MC.tensor.map f ×ₘ 𝟙 x) (MC.tensor.map g ×ₘ 𝟙 x)).hom
      rw [PrelaxFunctor.map₂_id]
      erw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
      simp
    have eS : ((((Pseudofunctor.id C).prod (A.freePseudofunctor x)).comp A.act).mapComp f g).hom =
        S.map₂ θ ≫ (S.mapComp ((f.1 ×ₘ f.2) ×ₘ 𝟙 x) ((g.1 ×ₘ g.2) ×ₘ 𝟙 x)).hom := by
      let F₂ := A.act.mapComp (f.2 ×ₘ 𝟙 x) (g.2 ×ₘ 𝟙 x)
      change A.act.map₂ (f := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x))
            (g := (f.1 ≫ g.1) ×ₘ (A.actHom f.2 (𝟙 x) ≫ A.actHom g.2 (𝟙 x)))
            (𝟙 _ ×ₘ (A.act.map₂ (f := (f.2 ≫ g.2) ×ₘ 𝟙 x) (g := (f.2 ≫ g.2) ×ₘ (𝟙 x ≫ 𝟙 x))
              (𝟙 (f.2 ≫ g.2) ×ₘ ℓ) ≫ F₂.hom)) ≫
          (A.act.mapComp (f.1 ×ₘ A.actHom f.2 (𝟙 x)) (g.1 ×ₘ A.actHom g.2 (𝟙 x))).hom =
        A.act.map₂ (f := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x))
            (g := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x ≫ 𝟙 x))
            (𝟙 (f.1 ≫ g.1) ×ₘ A.act.map₂ (f := (f.2 ≫ g.2) ×ₘ 𝟙 x)
              (g := (f.2 ≫ g.2) ×ₘ (𝟙 x ≫ 𝟙 x)) (𝟙 (f.2 ≫ g.2) ×ₘ ℓ)) ≫
          A.act.map₂ (f := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x ≫ 𝟙 x))
              (g := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x ≫ 𝟙 x))
              (((Pseudofunctor.id C).prod A.act).map₂
                (𝟙 ((f.1 ≫ g.1) ×ₘ ((f.2 ≫ g.2) ×ₘ (𝟙 x ≫ 𝟙 x))))) ≫
            A.act.map₂ (f := (f.1 ≫ g.1) ×ₘ A.actHom (f.2 ≫ g.2) (𝟙 x ≫ 𝟙 x))
              (g := (f.1 ≫ g.1) ×ₘ (A.actHom f.2 (𝟙 x) ≫ A.actHom g.2 (𝟙 x)))
              (𝟙 _ ×ₘ F₂.hom) ≫
            (A.act.mapComp (f.1 ×ₘ A.actHom f.2 (𝟙 x)) (g.1 ×ₘ A.actHom g.2 (𝟙 x))).hom
      rw [PrelaxFunctor.map₂_id]
      erw [PrelaxFunctor.map₂_id, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
      simp
    rw [eT, eS]
    exact key

/-- The data of the free module 2-functor at `x`. -/
def freeData : ModuleTwoFunctorData (regular MC) A where
  toPseudofunctor := A.freePseudofunctor x
  χ := A.freeχ x
  χ_isEquivalence p := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := A.assoc.inv.app ((p.1, p.2), x)) (g := A.assoc.hom.app ((p.1, p.2), x))
    (Reduction.modAppIso A.assoc.counit ((p.1, p.2), x)).symm
    (Reduction.modAppIso A.assoc.unit ((p.1, p.2), x)).symm, rfl⟩

end HigherFusion.ModuleTwoCategory
