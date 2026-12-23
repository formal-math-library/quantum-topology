/-
Transformations extend from objects that cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Family
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Squares

/-!
# Extension of transformations from covering objects

A transformation of two pseudofunctors at the 1-morphisms between given objects extends to all
objects if the given ones cover them.

## Main results

* `FurtherProofs.EmergentFermions.ObjectTrans.exists_extension`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.ObjectTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {ι : Type*} {R : ι → M} {F F' : M ⥤ᵖ N} (t : ObjectTrans R F F')

/-- The values of the extension at the 1-morphisms from the given objects. -/
@[simps, reducible]
def family (X : M) : ObjectFamily R F X (F'.obj X) where
  functor i :=
    { obj := fun x => t.app i ≫ F'.map x
      map := fun θ => t.app i ◁ F'.map₂ θ }
  act a x := (α_ _ _ _).symm ≪≫ whiskerRightIso (t.naturality a) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (F'.mapComp a x).symm
  act_naturality_left {i j a b} η x := by
    change F.map₂ η ▷ (t.app j ≫ F'.map x) ≫ (α_ _ _ _).inv ≫ (t.naturality b).hom ▷ F'.map x ≫
        (α_ _ _ _).hom ≫ t.app i ◁ (F'.mapComp b x).inv =
      ((α_ _ _ _).inv ≫ (t.naturality a).hom ▷ F'.map x ≫ (α_ _ _ _).hom ≫
        t.app i ◁ (F'.mapComp a x).inv) ≫ t.app i ◁ F'.map₂ (η ▷ x)
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, t.naturality_naturality]
    simp
  act_naturality_right {i j} a x y θ := by
    change F.map a ◁ t.app j ◁ F'.map₂ θ ≫ (α_ _ _ _).inv ≫ (t.naturality a).hom ▷ F'.map y ≫
        (α_ _ _ _).hom ≫ t.app i ◁ (F'.mapComp a y).inv =
      ((α_ _ _ _).inv ≫ (t.naturality a).hom ▷ F'.map x ≫ (α_ _ _ _).hom ≫
        t.app i ◁ (F'.mapComp a x).inv) ≫ t.app i ◁ F'.map₂ (a ◁ θ)
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  act_assoc {i j l} a b x := by
    have h := t.naturality_comp a b
    rw [← cancel_mono (t.app i ◁ (F'.mapComp a b).inv)] at h
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id] at h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [h, Pseudofunctor.map₂_associator]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp

/-- The action on a family, after a 1-morphism. -/
theorem family_act_comp {X Y : M} {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) (f : X ⟶ Y) :
    F.map a ◁ ((α_ _ _ _).hom ≫ t.app j ◁ (F'.mapComp x f).inv) ≫
        ((t.family Y).act a (x ≫ f)).hom =
      (α_ _ _ _).inv ≫ ((t.family X).act a x).hom ▷ F'.map f ≫ (α_ _ _ _).hom ≫
        t.app i ◁ (F'.mapComp (a ≫ x) f).inv ≫ t.app i ◁ F'.map₂ (α_ a x f).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

variable {θ : ∀ X, F.obj X ⟶ F'.obj X}
  (σ : ∀ {X : M} {i : ι} (x : R i ⟶ X), F.map x ≫ θ X ≅ t.app i ≫ F'.map x)

/-- The square of the extension, at a 1-morphism from a given object. -/
def atPoint {X Y : M} (f : X ⟶ Y) {i : ι} (x : R i ⟶ X) :
    F.map x ≫ F.map f ≫ θ Y ≅ F.map x ≫ θ X ≫ F'.map f :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp x f).symm (θ Y) ≪≫ σ (x ≫ f) ≪≫
    whiskerLeftIso (t.app i) (F'.mapComp x f) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (σ x).symm (F'.map f) ≪≫ α_ _ _ _

/-- The square at a 1-morphism from a given object, between its values. -/
theorem atPoint_comp {X Y : M} (f : X ⟶ Y) {i : ι} (x : R i ⟶ X) :
    (t.atPoint σ f x).hom ≫ ((α_ _ _ _).inv ≫ (σ x).hom ▷ F'.map f) ≫
        (α_ _ _ _).hom ≫ t.app i ◁ (F'.mapComp x f).inv =
      (α_ _ _ _).inv ≫ (F.mapComp x f).inv ▷ θ Y ≫ (σ (x ≫ f)).hom := by
  simp [atPoint]

variable (hσ : ∀ X, (t.family X).IsTo fun x => (σ x).hom)

include hσ

/-- The squares are natural in the 1-morphisms from a given object. -/
theorem atPoint_naturality {X Y : M} (f : X ⟶ Y) {i : ι} {x y : R i ⟶ X} (η : x ⟶ y) :
    F.map₂ η ▷ (F.map f ≫ θ Y) ≫ (t.atPoint σ f y).hom =
      (t.atPoint σ f x).hom ≫ F.map₂ η ▷ (θ X ≫ F'.map f) := by
  have h : t.app i ◁ F'.map₂ η ≫ (σ y).inv = (σ x).inv ≫ F.map₂ η ▷ θ X := by
    rw [Iso.comp_inv_eq, Category.assoc, (hσ X).naturality η, Iso.inv_hom_id_assoc]
  have h' : F.map₂ (η ▷ f) ▷ θ Y ≫ (σ (y ≫ f)).hom =
      (σ (x ≫ f)).hom ≫ t.app i ◁ F'.map₂ (η ▷ f) := (hσ Y).naturality (η ▷ f)
  have e : F.map₂ η ▷ F.map f ≫ (F.mapComp y f).inv = (F.mapComp x f).inv ≫ F.map₂ (η ▷ f) := by
    simp
  have e' : F'.map₂ (η ▷ f) ≫ (F'.mapComp y f).hom =
      (F'.mapComp x f).hom ≫ F'.map₂ η ▷ F'.map f := by
    simp
  simp only [atPoint, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (F.map₂ η ▷ F.map f), e,
    comp_whiskerRight_assoc, reassoc_of% h', ← Bicategory.whiskerLeft_comp_assoc, e',
    Bicategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc (t.app i ◁ F'.map₂ η), h, comp_whiskerRight_assoc,
    associator_naturality_left]

/-- The squares are compatible with the 1-morphisms between given objects. -/
theorem atPoint_comm {X Y : M} (f : X ⟶ Y) {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    (F.mapComp a x).hom ▷ (F.map f ≫ θ Y) ≫ (α_ _ _ _).hom ≫ F.map a ◁ (t.atPoint σ f x).hom =
      (t.atPoint σ f (a ≫ x)).hom ≫ (F.mapComp a x).hom ▷ (θ X ≫ F'.map f) ≫
        (α_ _ _ _).hom := by
  have hX := (hσ X).comm a x
  have hY := (hσ Y).comm a (x ≫ f)
  have hn : F.map₂ (α_ a x f).hom ▷ θ Y ≫ (σ (a ≫ x ≫ f)).hom =
      (σ ((a ≫ x) ≫ f)).hom ≫ t.app i ◁ F'.map₂ (α_ a x f).hom := (hσ Y).naturality (α_ a x f).hom
  have hc := t.family_act_comp a x f
  generalize (t.family X).act a x = A at *
  generalize (t.family Y).act a (x ≫ f) = B at *
  dsimp only [family_functor_obj] at *
  rw [← cancel_mono (F.map a ◁ ((α_ _ _ _).inv ≫ (σ x).hom ▷ F'.map f) ≫
    F.map a ◁ ((α_ _ _ _).hom ≫ t.app j ◁ (F'.mapComp x f).inv) ≫ B.hom)]
  calc ((F.mapComp a x).hom ▷ (F.map f ≫ θ Y) ≫ (α_ _ _ _).hom ≫
        F.map a ◁ (t.atPoint σ f x).hom) ≫ F.map a ◁ ((α_ _ _ _).inv ≫ (σ x).hom ▷ F'.map f) ≫
          F.map a ◁ ((α_ _ _ _).hom ≫ t.app j ◁ (F'.mapComp x f).inv) ≫ B.hom
      = (F.mapComp a x).hom ▷ (F.map f ≫ θ Y) ≫ (α_ _ _ _).hom ≫
          F.map a ◁ ((α_ _ _ _).inv ≫ (F.mapComp x f).inv ▷ θ Y) ≫
            F.map a ◁ (σ (x ≫ f)).hom ≫ B.hom := by
        have h := congrArg (F.map a ◁ ·) (t.atPoint_comp σ f x)
        simp only [Bicategory.whiskerLeft_comp, Category.assoc] at h ⊢
        rw [reassoc_of% h]
    _ = (α_ _ _ _).inv ≫ (F.mapComp (a ≫ x) f).inv ▷ θ Y ≫ F.map₂ (α_ a x f).hom ▷ θ Y ≫
          (σ (a ≫ x ≫ f)).hom := by
        rw [hY]
        simp
    _ = (t.atPoint σ f (a ≫ x)).hom ≫ ((α_ _ _ _).inv ≫ (σ (a ≫ x)).hom ▷ F'.map f) ≫
          (α_ _ _ _).hom ≫ t.app i ◁ (F'.mapComp (a ≫ x) f).inv ≫
            t.app i ◁ F'.map₂ (α_ a x f).hom := by
        rw [hn]
        have h := t.atPoint_comp σ f (a ≫ x)
        simp only [Category.assoc] at h ⊢
        rw [reassoc_of% h]
    _ = (t.atPoint σ f (a ≫ x)).hom ≫ ((α_ _ _ _).inv ≫ ((F.mapComp a x).hom ▷ θ X ≫
          (α_ _ _ _).hom ≫ F.map a ◁ (σ x).hom ≫ A.hom) ▷ F'.map f) ≫
          (α_ _ _ _).hom ≫ t.app i ◁ (F'.mapComp (a ≫ x) f).inv ≫
            t.app i ◁ F'.map₂ (α_ a x f).hom := by
        rw [hX]
        simp
    _ = _ := by
        rw [hc]
        simp

/-- The value at an isomorphic 1-morphism. -/
theorem value_congr {X : M} {i : ι} {x y : R i ⟶ X} (η : x ≅ y) :
    (σ y).hom = F.map₂ η.inv ▷ θ X ≫ (σ x).hom ≫ t.app i ◁ F'.map₂ η.hom := by
  have h : F.map₂ η.inv ▷ θ X ≫ (σ x).hom = (σ y).hom ≫ t.app i ◁ F'.map₂ η.inv :=
    (hσ X).naturality η.inv
  rw [reassoc_of% h, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, η.inv_hom_id]
  simp

omit hσ

variable {n : ∀ {X Y : M} (f : X ⟶ Y), F.map f ≫ θ Y ≅ θ X ≫ F'.map f}
  (hn : ∀ {X Y : M} (f : X ⟶ Y) {i : ι} (x : R i ⟶ X),
    F.map x ◁ (n f).hom = (t.atPoint σ f x).hom)

include hn in
/-- The value at a composite 1-morphism. -/
theorem value_comp {X Y : M} {i : ι} (x : R i ⟶ X) (f : X ⟶ Y) :
    (σ (x ≫ f)).hom = (F.mapComp x f).hom ▷ θ Y ≫ (α_ _ _ _).hom ≫ F.map x ◁ (n f).hom ≫
      (α_ _ _ _).inv ≫ (σ x).hom ▷ F'.map f ≫ (α_ _ _ _).hom ≫
        t.app i ◁ (F'.mapComp x f).inv := by
  simp [hn, atPoint]

include hσ hn

/-- The squares of the extension are natural, after a 1-morphism from a given object. -/
theorem extend_naturality {X Y : M} {f g : X ⟶ Y} (η : f ⟶ g) {i : ι} (x : R i ⟶ X) :
    F.map x ◁ (F.map₂ η ▷ θ Y ≫ (n g).hom) = F.map x ◁ ((n f).hom ≫ θ X ◁ F'.map₂ η) := by
  have hη : F.map₂ (x ◁ η) ▷ θ Y ≫ (σ (x ≫ g)).hom =
      (σ (x ≫ f)).hom ≫ t.app i ◁ F'.map₂ (x ◁ η) := (hσ Y).naturality (x ◁ η)
  simp only [Bicategory.whiskerLeft_comp, hn, atPoint, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have h₁ : F.map x ◁ F.map₂ η ▷ θ Y =
      (α_ _ _ _).inv ≫ (F.map x ◁ F.map₂ η) ▷ θ Y ≫ (α_ _ _ _).hom := by bicategory
  have h₂ : F.map x ◁ F.map₂ η = (F.mapComp x f).inv ≫ F.map₂ (x ◁ η) ≫ (F.mapComp x g).hom := by
    simp
  rw [h₁, h₂]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hη]
  simp only [F'.map₂_whisker_left, Bicategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The square of the extension at an identity, after a 1-morphism from a given object. -/
theorem extend_id {X : M} {i : ι} (x : R i ⟶ X) :
    F.map x ◁ ((n (𝟙 X)).hom ≫ θ X ◁ (F'.mapId X).hom) =
      F.map x ◁ ((F.mapId X).hom ▷ θ X ≫ (λ_ _).hom ≫ (ρ_ _).inv) := by
  have hρ : F'.map₂ (ρ_ x).inv ≫ (F'.mapComp x (𝟙 X)).hom =
      (ρ_ (F'.map x)).inv ≫ F'.map x ◁ (F'.mapId X).inv := by
    simp [Pseudofunctor.Whitehead.map₂_rightUnitor_inv']
  rw [Bicategory.whiskerLeft_comp, hn]
  simp only [atPoint, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [t.value_congr σ hσ (ρ_ x).symm]
  simp only [Pseudofunctor.map₂_right_unitor, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight,
    Category.assoc, Bicategory.whiskerLeft_comp]
  simp [← Bicategory.whiskerLeft_comp_assoc (t.app i), hρ]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The squares of the extension compose, after a 1-morphism from a given object. -/
theorem extend_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) {i : ι} (x : R i ⟶ X) :
    F.map x ◁ ((n (f ≫ g)).hom ≫ θ X ◁ (F'.mapComp f g).hom) =
      F.map x ◁ ((F.mapComp f g).hom ▷ θ Z ≫ (α_ _ _ _).hom ≫ F.map f ◁ (n g).hom ≫
        (α_ _ _ _).inv ≫ (n f).hom ▷ F'.map g ≫ (α_ _ _ _).hom) := by
  rw [Bicategory.whiskerLeft_comp, hn]
  simp only [atPoint, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [t.value_congr σ hσ (α_ x f g), t.value_comp σ hn (x ≫ f) g, t.value_comp σ hn x f]
  simp only [Pseudofunctor.Whitehead.map₂_associator_inv', Pseudofunctor.map₂_associator,
    comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp]
  simp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (((F.mapComp x f).inv) ▷ _),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  rw [associator_inv_naturality_right_assoc (t.app i) (F'.map x), whisker_exchange_assoc]
  simp

omit hσ hn

/-- The extension at the given objects. -/
def atUnit (i : ι) : θ (R i) ≅ t.app i :=
  (λ_ _).symm ≪≫ whiskerRightIso (F.mapId _).symm _ ≪≫ σ (𝟙 (R i)) ≪≫
    whiskerLeftIso _ (F'.mapId _) ≪≫ ρ_ _

include hσ hn in
/-- The value at a 1-morphism between given objects, from the square of the extension. -/
theorem atUnit_left {i j : ι} (a : R i ⟶ R j) :
    (n a).hom ≫ (t.atUnit σ i).hom ▷ F'.map a = (σ a).hom := by
  have h : F.map₂ (λ_ a).inv ≫ (F.mapComp (𝟙 _) a).hom =
      (λ_ (F.map a)).inv ≫ (F.mapId _).inv ▷ F.map a := by
    rw [← cancel_epi (F.map₂ (λ_ a).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id]
    simp
  rw [t.value_congr σ hσ (λ_ a), t.value_comp σ hn (𝟙 _) a, Category.assoc,
    ← comp_whiskerRight_assoc, h]
  simp [atUnit]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  simp

include hσ in
/-- The value at a 1-morphism between given objects, from the given square. -/
theorem atUnit_right {i j : ι} (a : R i ⟶ R j) :
    F.map a ◁ (t.atUnit σ j).hom ≫ (t.naturality a).hom = (σ a).hom := by
  have h : (σ (a ≫ 𝟙 (R j))).hom = (F.mapComp a (𝟙 _)).hom ▷ θ (R j) ≫ (α_ _ _ _).hom ≫
      F.map a ◁ (σ (𝟙 (R j))).hom ≫ ((t.family (R j)).act a (𝟙 (R j))).hom := by
    simp only [(hσ _).comm a (𝟙 (R j)), Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  have h' : F.map₂ (ρ_ a).inv ≫ (F.mapComp a (𝟙 _)).hom =
      (ρ_ (F.map a)).inv ≫ F.map a ◁ (F.mapId _).inv := by
    simp [Pseudofunctor.Whitehead.map₂_rightUnitor_inv']
  rw [t.value_congr σ hσ (ρ_ a), h, Category.assoc, ← comp_whiskerRight_assoc, h']
  simp [atUnit]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  simp

variable [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N]

include k in
/-- Transformations extend from objects that cover. -/
theorem exists_extension (hR : ∀ X, ∃ c : ObjectCover R X, c.Splits F ∧ c.Splits F')
    (hN : ∀ a b : N, IsIdempotentComplete (a ⟶ b)) [∀ a b : N, HasFiniteBiproducts (a ⟶ b)] :
    ∃ (θ : F ⟶ F') (e : ∀ i, θ.app (R i) ≅ t.app i), ∀ {i j : ι} (c : R i ⟶ R j),
      F.map c ◁ (e j).hom ≫ (t.naturality c).hom =
        (θ.naturality c).hom ≫ (e i).hom ▷ F'.map c := by
  choose c hc hc' using hR
  have hθ (X : M) : ∃ (g : F.obj X ⟶ F'.obj X) (σ : ∀ {i : ι} (x : R i ⟶ X),
      F.map x ≫ g ≅ t.app i ≫ F'.map x), (t.family X).IsTo fun x => (σ x).hom := by
    refine ObjectFamily.exists_realisation (W := t.family X) (c X) k (hc X) (hN _ _)
      fun {i} x => ?_
    simp only [← whiskerLeft_sum (k := k), (c X).sum_map₂_part k (hc' X),
      Bicategory.whiskerLeft_id]
  choose θ σ hσ using hθ
  have hn {X Y : M} (f : X ⟶ Y) : ∃ n : F.map f ≫ θ Y ≅ θ X ≫ F'.map f,
      ∀ {i : ι} (x : R i ⟶ X), F.map x ◁ n.hom = (t.atPoint (fun {X} => σ X) f x).hom :=
    (c X).exists_lift_iso k _ (t.atPoint_naturality _ hσ f) (t.atPoint_comm _ hσ f) (hc X)
  choose n hn using @hn
  let Θ : F ⟶ F' :=
    { app := θ
      naturality := n
      naturality_naturality := fun η =>
        (c _).hom_ext k (hc _) fun i => t.extend_naturality _ hσ hn η _
      naturality_id := fun X => (c _).hom_ext k (hc _) fun i => t.extend_id _ hσ hn _
      naturality_comp := fun f g => (c _).hom_ext k (hc _) fun i => t.extend_comp _ hσ hn f g _ }
  exact ⟨Θ, t.atUnit fun {X} => σ X, fun a =>
    (t.atUnit_right _ hσ a).trans (t.atUnit_left _ hσ hn a).symm⟩

end FurtherProofs.EmergentFermions.ObjectTrans

end
