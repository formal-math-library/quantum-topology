import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyMaps

/-!
# Exact functors with a shift by two

Let exact functors commute with given exact endofunctors. On derived categories they commute with
these endofunctors followed by a shift by two. This is compatible with composites and with
transformations of functors.

## Main definitions

* `WebsterWilliamson.doubleShift W`: an exact functor with a shift by two.
* `WebsterWilliamson.doubleShiftIso e`: exact functors commute with exact functors with a shift.
* `WebsterWilliamson.IsPasting s s' s'' c`, `WebsterWilliamson.Respects α s s'`: composites and
  transformations of functors that commute with endofunctors.

## Main results

* `WebsterWilliamson.IsPasting.doubleShiftIso`: composites of exact functors.
* `WebsterWilliamson.Respects.doubleShiftIso`: transformations of exact functors.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {V : A ⥤ A} {V' : B ⥤ B}
  {V'' : C ⥤ C} {F F' : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}

/-- Let `F` and `G` commute with endofunctors. Then so does their composite `H`, and the isomorphism
for `H` is composed of those for `F` and `G`. -/
def IsPasting (s : V ⋙ F ≅ F ⋙ V') (s' : V' ⋙ G ≅ G ⋙ V'') (s'' : V ⋙ H ≅ H ⋙ V'')
    (c : F ⋙ G ≅ H) : Prop :=
  ∀ X, G.map (s.hom.app X) ≫ s'.hom.app (F.obj X) ≫ V''.map (c.hom.app X) =
    c.hom.app (V.obj X) ≫ s''.hom.app X

/-- A transformation of functors that commute with endofunctors respects the isomorphisms. -/
def Respects (α : F ⟶ F') (s : V ⋙ F ≅ F ⋙ V') (s' : V ⋙ F' ≅ F' ⋙ V') : Prop :=
  ∀ X, α.app (V.obj X) ≫ s'.hom.app X = s.hom.app X ≫ V'.map (α.app X)

end

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

/-- An exact functor with a shift by two. -/
abbrev doubleShift (W : A ⥤ A) [W.Additive] [PreservesFiniteLimits W]
    [PreservesFiniteColimits W] : Plus A ⥤ Plus A :=
  W.mapDerivedPlus ⋙ shiftFunctor _ (2 : ℤ)

variable {W : A ⥤ A} {W' : B ⥤ B} {W'' : C ⥤ C} [W.Additive] [W'.Additive] [W''.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits W']
  [PreservesFiniteColimits W'] [PreservesFiniteLimits W''] [PreservesFiniteColimits W'']

section Composite

variable {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact functors that commute with functors commute with them after a shift by two. -/
def doubleShiftIso (e : W ⋙ F ≅ F ⋙ W') :
    doubleShift W ⋙ F.mapDerivedPlus ≅ F.mapDerivedPlus ⋙ doubleShift W' :=
  Functor.isoWhiskerLeft W.mapDerivedPlus (F.mapDerivedPlus.commShiftIso (2 : ℤ)) ≪≫
    Functor.isoWhiskerRight (Functor.mapDerivedPlusSquare W F F W' e) (shiftFunctor _ (2 : ℤ))

theorem mapDerivedPlusSquare_comp_app {A' : Type*} [Category* A'] [Abelian A']
    [HasDerivedCategory A'] {F' : A ⥤ A'} {G' : A' ⥤ C} [F'.Additive] [G'.Additive]
    [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (α : F ⋙ G ≅ F' ⋙ G') (Y : Plus A)
    [PreservesFiniteLimits (F' ⋙ G')] [PreservesFiniteColimits (F' ⋙ G')] :
    (Functor.mapDerivedPlusSquare F G F' G' α).hom.app Y ≫
      (derivedPlusCompIso (Iso.refl (F' ⋙ G'))).hom.app Y = (derivedPlusCompIso α).hom.app Y := by
  have h : (derivedPlusCompIso (Iso.refl (F' ⋙ G'))).hom = (F'.mapDerivedPlusComp G').inv :=
    (congrArg (_ ≫ ·) (congrArg Iso.hom (mapDerivedPlus_refl _))).trans (Category.comp_id _)
  have key {X Y Z V : Plus C} (a : X ⟶ Y) (b : Y ⟶ Z) (i : Z ≅ V) :
      (a ≫ b ≫ i.hom) ≫ i.inv = a ≫ b := by
    simp
  exact (congrArg (_ ≫ ·) (congr_app h Y)).trans (key _ _ ((F'.mapDerivedPlusComp G').app Y))

namespace IsPasting

variable {e : W ⋙ F ≅ F ⋙ W'} {e' : W' ⋙ G ≅ G ⋙ W''} {e'' : W ⋙ H ≅ H ⋙ W''} {c : F ⋙ G ≅ H}
  (h : IsPasting e e' e'' c)

include h

theorem mapDerivedPlusSquare : IsPasting (Functor.mapDerivedPlusSquare W F F W' e)
    (Functor.mapDerivedPlusSquare W' G G W'' e') (Functor.mapDerivedPlusSquare W H H W'' e'')
    (derivedPlusCompIso c) := by
  intro Y
  have i₁ : PreservesFiniteLimits (H ⋙ W'') := comp_preservesFiniteLimits _ _
  have i₂ : PreservesFiniteColimits (H ⋙ W'') := comp_preservesFiniteColimits _ _
  have i₃ : PreservesFiniteLimits (G ⋙ W'') := comp_preservesFiniteLimits _ _
  have i₄ : PreservesFiniteColimits (G ⋙ W'') := comp_preservesFiniteColimits _ _
  have i₅ : PreservesFiniteLimits (F ⋙ W') := comp_preservesFiniteLimits _ _
  have i₆ : PreservesFiniteColimits (F ⋙ W') := comp_preservesFiniteColimits _ _
  let c₂ : (F ⋙ W') ⋙ G ≅ H ⋙ W'' := Functor.isoWhiskerLeft F e' ≪≫ Functor.isoWhiskerRight c W''
  let c₄ : F ⋙ G ⋙ W'' ≅ H ⋙ W'' := Functor.isoWhiskerRight c W''
  have h₁ := derivedPlusCompIso_assoc e c₂ c e'' (fun X ↦ h X) Y
  have h₂ := derivedPlusCompIso_assoc (Iso.refl (F ⋙ W')) c₂ e' c₄ (fun X ↦ by simp [c₂, c₄]) Y
  have h₃ := derivedPlusCompIso_assoc c (Iso.refl (H ⋙ W'')) (Iso.refl (G ⋙ W'')) c₄
    (fun X ↦ by simp [c₄]) Y
  have h₄ := mapDerivedPlusSquare_comp_app e Y
  have h₅ := mapDerivedPlusSquare_comp_app e' (F.mapDerivedPlus.obj Y)
  have h₆ := mapDerivedPlusSquare_comp_app e'' Y
  rw [← cancel_mono ((derivedPlusCompIso (Iso.refl (H ⋙ W''))).hom.app Y)]
  simp only [Category.assoc]
  rw [h₆, h₃, reassoc_of% h₅, ← h₂, ← h₁, ← h₄, Functor.map_comp, Category.assoc]

/-- The isomorphisms for two exact functors give that for their composite. -/
theorem doubleShiftIso : IsPasting (doubleShiftIso e) (WebsterWilliamson.doubleShiftIso e')
    (WebsterWilliamson.doubleShiftIso e'') (derivedPlusCompIso c) := by
  intro Y
  have h₁ := congrArg (shiftFunctor (Plus C) (2 : ℤ)).map (h.mapDerivedPlusSquare Y)
  have h₂ := NatTrans.shift_app_comm (derivedPlusCompIso c).hom (2 : ℤ) (W.mapDerivedPlus.obj Y)
  have h₃ := (G.mapDerivedPlus.commShiftIso (2 : ℤ)).hom.naturality
    ((Functor.mapDerivedPlusSquare W F F W' e).hom.app Y)
  rw [Functor.commShiftIso_comp_hom_app] at h₂
  simp only [WebsterWilliamson.doubleShiftIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc, Functor.comp_map,
    Functor.comp_obj] at h₁ h₂ h₃ ⊢
  rw [← reassoc_of% h₂, ← h₁, reassoc_of% h₃]

end IsPasting

end Composite

namespace Respects

variable {F F' : A ⥤ B} [F.Additive] [F'.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {e : W ⋙ F ≅ F ⋙ W'} {e' : W ⋙ F' ≅ F' ⋙ W'} {α : F ⟶ F'} (h : Respects α e e')

include h

theorem mapDerivedPlusSquare : Respects (NatTrans.mapDerivedPlus α)
    (Functor.mapDerivedPlusSquare W F F W' e) (Functor.mapDerivedPlusSquare W F' F' W' e') := by
  have h₁ := mapDerivedPlusComp_inv_naturality (F := W) α
  have h₂ : Functor.whiskerLeft W α ≫ e'.hom = e.hom ≫ Functor.whiskerRight α W' :=
    NatTrans.ext (funext h)
  replace h₂ := congrArg NatTrans.mapDerivedPlus h₂
  have h₃ := mapDerivedPlusComp_inv_whiskerRight (G := W') α
  rw [mapDerivedPlus_comp, mapDerivedPlus_comp] at h₂
  have key {P P' Q Q' R R' T T' : Plus A ⥤ Plus B} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : Q ⟶ R}
      {b' : Q' ⟶ R'} (c : T ≅ R) (c' : T' ≅ R') {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'}
      {t : T ⟶ T'} (h₁ : a ≫ q = p ≫ a') (h₂ : q ≫ b' = b ≫ r) (h₃ : c.hom ≫ r = t ≫ c'.hom) :
      p ≫ a' ≫ b' ≫ c'.inv = (a ≫ b ≫ c.inv) ≫ t := by
    have h₃' : r ≫ c'.inv = c.inv ≫ t := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h₃]
    rw [← reassoc_of% h₁, reassoc_of% h₂, Category.assoc, Category.assoc, h₃']
  exact congr_app (key (F.mapDerivedPlusComp W').symm (F'.mapDerivedPlusComp W').symm h₁ h₂ h₃)

/-- The isomorphism is natural in the exact functor. -/
theorem doubleShiftIso : Respects (NatTrans.mapDerivedPlus α) (doubleShiftIso e)
    (WebsterWilliamson.doubleShiftIso e') := by
  intro Y
  have h₁ := congrArg (shiftFunctor (Plus B) (2 : ℤ)).map (h.mapDerivedPlusSquare Y)
  have h₂ := NatTrans.shift_app_comm (NatTrans.mapDerivedPlus α) (2 : ℤ) (W.mapDerivedPlus.obj Y)
  simp only [WebsterWilliamson.doubleShiftIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc, Functor.comp_map,
    Functor.comp_obj] at h₁ h₂ ⊢
  rw [← reassoc_of% h₂, h₁]

end Respects

end WebsterWilliamson
