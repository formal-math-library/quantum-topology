import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.Lemmas.TensorCat.Suspension.PairingExists
import Canon.Lemmas.TensorCat.Suspension.Tensor

/-!
# Uniqueness of the relative Deligne tensor product as a homomorphism

A homomorphism of two variables that is the relative Deligne tensor product over a braided fusion
category is a choice of universal pairings of module categories, and it is equivalent to the
product of any other choice: the comparisons of the products are fixed by the objects `x ⊠ y`, and
so are their naturality squares.

The right action `x ⊙ b = b ⊙ x` is here through the braiding of `B`, and not through its inverse as
in `TensorCat.RelativeDeligneTensor`, which is the case of the reversed braiding.

## Main definitions

* `TensorCat.RelativeDeligneFunctor`: the data of the product as a homomorphism.
* `FurtherTheory.RelativeDeligne.restrict`: equivalent homomorphisms restrict to equivalent ones.
* `FurtherTheory.RelativeDeligne.products`: the values as chosen products.
* `FurtherTheory.RelativeDeligne.equivalenceTensor`: uniqueness.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction braidedRightAction

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- For a braided fusion category `B`, data exhibiting a homomorphism `T` of two variables on the
2-category of finite semisimple left `B`-module categories as the relative Deligne tensor product,
a module category being a bimodule category through the braiding: on objects `T(X, Y)` receives a
universal balanced functor `(x, y) ↦ x ⊠ y` that commutes with the action of `B` through `X`; on
1-morphisms `T(F, G)(x ⊠ y) ≅ F x ⊠ G y`, compatibly with the balancing, the actions, the
2-morphisms, the composites and the identities. -/
structure RelativeDeligneFunctor [IsFusion k B]
    (T : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ × SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ ⥤ᵖ
      SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) where
  /-- The balanced functor `(x, y) ↦ x ⊠ y` into the tensor product of two objects. -/
  box (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) :
    BalancedFunctor k B X.carrier Y.carrier (T.obj (X, Y)).carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneProduct (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) :
    IsRelativeDeligneProduct k (box X Y)
  /-- For fixed `y` the functor `x ↦ x ⊠ y` commutes with the actions of `B`. -/
  [boxLinear (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (y : Y.carrier) :
    ((box X Y).functor.flip.obj y).LeftLinear B]
  /-- The lineators are natural in `y`. -/
  lineator_natural (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (a : B) (x : X.carrier)
      {y y' : Y.carrier} (g : y ⟶ y') :
    ((box X Y).functor.obj (a ⊙ₗ x)).map g ≫ δₗ ((box X Y).functor.flip.obj y') a x =
      δₗ ((box X Y).functor.flip.obj y) a x ≫ a ⊴ₗ ((box X Y).functor.obj x).map g
  /-- The lineators commute with the balancing up to the middle associator of `X`. -/
  lineator_balancing (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (a : B) (x : X.carrier) (b : B)
      (y : Y.carrier) :
    letI := braidedBimoduleCategory B X.carrier
    ((box X Y).balancing (a ⊙ₗ x) b y).hom ≫ δₗ ((box X Y).functor.flip.obj (b ⊙ₗ y)) a x =
      ((box X Y).functor.map (BimoduleCategory.middleAssocIso a x b).hom).app y ≫
        δₗ ((box X Y).functor.flip.obj y) a (x ⊙ᵣ b) ≫ a ⊴ₗ ((box X Y).balancing x b y).hom
  /-- The tensor product of two module functors takes `x ⊠ y` to `F x ⊠ G y`. -/
  boxMap {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (x : X.carrier) (y : Y.carrier) :
    (T.map (F ×ₘ G)).functor.obj (boxObj (box X Y) x y) ≅
      boxObj (box X' Y') (F.functor.obj x) (G.functor.obj y)
  /-- `boxMap` is natural. -/
  boxMap_natural {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) :
    (T.map (F ×ₘ G)).functor.map (boxHom (box X Y).functor f g) ≫ (boxMap F G x₂ y₂).hom =
      (boxMap F G x₁ y₁).hom ≫ boxHom (box X' Y').functor (F.functor.map f) (G.functor.map g)
  /-- `boxMap` commutes with the balancings. -/
  boxMap_balancing {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (x : X.carrier) (b : B) (y : Y.carrier) :
    (T.map (F ×ₘ G)).functor.map ((box X Y).balancing x b y).hom ≫
        (boxMap F G x (b ⊙ₗ y)).hom ≫
        ((box X' Y').functor.obj (F.functor.obj x)).map (δᵣ G.functor y (mop b)) =
      (boxMap F G (b ⊙ₗ x) y).hom ≫
        ((box X' Y').functor.map (δᵣ F.functor x (mop b))).app (G.functor.obj y) ≫
          ((box X' Y').balancing (F.functor.obj x) b (G.functor.obj y)).hom
  /-- `boxMap` commutes with the actions of `B`. -/
  boxMap_lineator {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (a : B) (x : X.carrier) (y : Y.carrier) :
    (T.map (F ×ₘ G)).functor.map (δₗ ((box X Y).functor.flip.obj y) a x) ≫
        δᵣ (T.map (F ×ₘ G)).functor (boxObj (box X Y) x y) (mop a) ≫
        a ⊴ₗ (boxMap F G x y).hom =
      (boxMap F G (a ⊙ₗ x) y).hom ≫
        ((box X' Y').functor.map (δᵣ F.functor x (mop a))).app (G.functor.obj y) ≫
          δₗ ((box X' Y').functor.flip.obj (G.functor.obj y)) a (F.functor.obj x)
  /-- `boxMap` commutes with the module transformations. -/
  boxMap_map₂ {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
      (η : F ⟶ F') (θ : G ⟶ G') (x : X.carrier) (y : Y.carrier) :
    (T.map₂ (η ×ₘ θ)).1.app (boxObj (box X Y) x y) ≫ (boxMap F' G' x y).hom =
      (boxMap F G x y).hom ≫ boxHom (box X' Y').functor (η.1.app x) (θ.1.app y)
  /-- `boxMap` commutes with composition. -/
  boxMap_comp {X X' X'' Y Y' Y'' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X')
      (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') (x : X.carrier) (y : Y.carrier) :
    (T.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app (boxObj (box X Y) x y) ≫
        (T.map (F' ×ₘ G')).functor.map (boxMap F G x y).hom ≫
          (boxMap F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (boxMap (F ≫ F') (G ≫ G') x y).hom
  /-- `boxMap` commutes with the identities. -/
  boxMap_id (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (x : X.carrier) (y : Y.carrier) :
    (T.mapId (X, Y)).hom.1.app (boxObj (box X Y) x y) =
      (boxMap (𝟙 X) (𝟙 Y) x y).hom

end TensorCat

open CategoryTheory TensorCat TensorCat.Suspension CategoryTheory.SemisimpleModuleCat
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherTheory.RelativeDeligne

section Restriction

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {C₂ : Type u₂} [Bicategory.{w₂, v₂} C₂]
  {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃] {F G : Pseudofunctor C₂ C₃}

/-- The component of an equivalence of homomorphisms. -/
def appEquivalence (t : Bicategory.Equivalence F G) (x : C₂) :
    Bicategory.Equivalence (F.obj x) (G.obj x) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := t.hom.app x) (g := t.inv.app x)
    ⟨t.unit.hom.as.app x, t.unit.inv.as.app x, congrArg (fun m => m.as.app x) t.unit.hom_inv_id,
      congrArg (fun m => m.as.app x) t.unit.inv_hom_id⟩
    ⟨t.counit.hom.as.app x, t.counit.inv.as.app x,
      congrArg (fun m => m.as.app x) t.counit.hom_inv_id,
      congrArg (fun m => m.as.app x) t.counit.inv_hom_id⟩

/-- Equivalent homomorphisms restrict to equivalent ones. -/
def restrict (H : Pseudofunctor C₁ C₂) (t : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (H.comp F) (H.comp G) :=
  Pseudofunctor.equivalenceOfApp (F := H.comp F) (G := H.comp G)
    (fun x => appEquivalence t (H.obj x)) (fun f => t.hom.naturality (H.map f))
    (fun η => t.hom.naturality_naturality (H.map₂ η))
    (fun x => by
      change (t.hom.naturality (H.map (𝟙 x))).hom ≫ t.hom.app (H.obj x) ◁
          (G.map₂ (H.mapId x).hom ≫ (G.mapId (H.obj x)).hom) =
        (F.map₂ (H.mapId x).hom ≫ (F.mapId (H.obj x)).hom) ▷ t.hom.app (H.obj x) ≫
          (λ_ (t.hom.app (H.obj x))).hom ≫ (ρ_ (t.hom.app (H.obj x))).inv
      rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, ← t.hom.naturality_id,
        t.hom.naturality_naturality_assoc])
    fun {x y z} f g => by
      change (t.hom.naturality (H.map (f ≫ g))).hom ≫ t.hom.app (H.obj x) ◁
          (G.map₂ (H.mapComp f g).hom ≫ (G.mapComp (H.map f) (H.map g)).hom) =
        (F.map₂ (H.mapComp f g).hom ≫ (F.mapComp (H.map f) (H.map g)).hom) ▷
            t.hom.app (H.obj z) ≫ (α_ _ _ _).hom ≫
          F.map (H.map f) ◁ (t.hom.naturality (H.map g)).hom ≫ (α_ _ _ _).inv ≫
            (t.hom.naturality (H.map f)).hom ▷ G.map (H.map g) ≫ (α_ _ _ _).hom
      rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, ← t.hom.naturality_comp,
        t.hom.naturality_naturality_assoc]

end Restriction

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction braidedRightAction

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [TensorCat.IsFusion k B]
  {T : Pseudofunctor (CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ ×
    CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
      (CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}
  (d : RelativeDeligneFunctor T)

section Pairing

open MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

/-- The universal balanced functor of a product with its lineators. -/
def lineators (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    BalancedLineators X Y (T.obj (X, Y)) :=
  letI := d.boxLinear
  { functor := (d.box X Y).functor
    isRightExactBilinear := (d.box X Y).isRightExactBilinear
    bal := fun x c y => (d.box X Y).balancing x (unmop c) y
    bal_natural := fun {x x' y y'} f g c => by
      have h := (d.box X Y).balancing_naturality f (𝟙 (unmop c)) g
      change ((d.box X Y).functor.map (f ⊵ᵣ c ≫ x' ⊴ᵣ 𝟙 c)).app y ≫
          ((d.box X Y).functor.obj (x' ⊙ᵣ c)).map g ≫
            ((d.box X Y).balancing x' (unmop c) y').hom =
        ((d.box X Y).balancing x (unmop c) y).hom ≫
          ((d.box X Y).functor.map f).app (y ⊙ᵣ c) ≫
            ((d.box X Y).functor.obj x').map (g ⊙ᵣₘ 𝟙 c) at h
      simp only [actionHomRight_id, actionHom_id, Category.comp_id] at h
      exact h
    bal_naturalA := fun x y {c c'} g => by
      have h := (d.box X Y).balancing_naturality (m := x) (m' := x) (𝟙 x) g.unmop (𝟙 y)
      change ((d.box X Y).functor.map (𝟙 x ⊵ᵣ c ≫ x ⊴ᵣ g)).app y ≫
          ((d.box X Y).functor.obj (x ⊙ᵣ c')).map (𝟙 y) ≫
            ((d.box X Y).balancing x (unmop c') y).hom =
        ((d.box X Y).balancing x (unmop c) y).hom ≫
          ((d.box X Y).functor.map (𝟙 x)).app (y ⊙ᵣ c) ≫
            ((d.box X Y).functor.obj x).map (𝟙 y ⊙ᵣₘ g) at h
      simp only [MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.id_actionHom,
        Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h
      exact (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
        (h.trans (congrArg (_ ≫ ·) (Category.id_comp _)))
    bal_pentagon := fun x y c c' => (d.box X Y).pentagon x (unmop c') (unmop c) y
    bal_unit := fun x y => (d.box X Y).triangle x y
    lin := fun x y c =>
      (Functor.LeftLinear.μₗIso ((d.box X Y).functor.flip.obj y) (unmop c) x).symm
    lin_natural := fun f y c =>
      δₗ_naturality_right ((d.box X Y).functor.flip.obj y) (unmop c) f
    lin_natural_snd := fun x {_ _} g c => d.lineator_natural X Y (unmop c) x g
    lin_naturalA := fun x y {_ _} g =>
      δₗ_naturality_left ((d.box X Y).functor.flip.obj y) g.unmop x
    lin_assoc := fun x y c c' =>
      δₗ_associativity ((d.box X Y).functor.flip.obj y) (unmop c') (unmop c) x
    lin_unit := fun x y => δₗ_unitality_hom ((d.box X Y).functor.flip.obj y) x
    bal_lin := fun x c e y => d.lineator_balancing X Y (unmop c) x (unmop e) y }

/-- The universal balanced functor of a product as a pairing of module categories. -/
def pairing (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) : Pairing X Y (T.obj (X, Y)) :=
  (lineators d X Y).toPairing

/-- The pairing is universal. -/
theorem isUniversal (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    (pairing d X Y).IsUniversal := by
  refine isUniversal_of_isRelativeDeligneProduct (lineators d X Y).toPairing_crossed
    ((d.isRelativeDeligneProduct X Y).of_iso ?_)
  refine BalancedFunctor.isoMk (NatIso.ofComponents (fun x => NatIso.ofComponents
      (fun y => Iso.refl _) fun {y y'} g => ?_) fun {x x'} f => ?_) fun x b y => ?_
  · change ((d.box X Y).functor.obj x).map g ≫ 𝟙 _ =
      𝟙 _ ≫ ((d.box X Y).functor.map (𝟙 x)).app y ≫ ((d.box X Y).functor.obj x).map g
    simp
  · ext y
    change ((d.box X Y).functor.map f).app y ≫ 𝟙 _ =
      𝟙 _ ≫ ((d.box X Y).functor.map f).app y ≫ ((d.box X Y).functor.obj x').map (𝟙 y)
    simp
  · change ((d.box X Y).balancing x b y).hom ≫ 𝟙 _ =
      𝟙 _ ≫ (balIso (lineators d X Y).toPairing x (mop b) y).hom
    rw [BalancedLineators.balIso_toPairing, Category.comp_id]
    exact (Category.id_comp _).symm

variable {X X' X'' Y Y' Y'' : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- Two squares over an isomorphism give the square over the other composite. -/
theorem comm_inv_comp {C D : Type*} [Category C] [Category D] (R : C ⥤ D) {p q r : C}
    {p' q' s s' t t' : D} (b : p ≅ q) {l : p ⟶ r} {e : R.obj r ⟶ t} {m : t ⟶ t'}
    {f : R.obj p ⟶ p'} {g : p' ⟶ s} {f' : R.obj q ⟶ q'} {g' : q' ⟶ s'} (b' : s ≅ s')
    {l' : s ⟶ t'} (hl : f ≫ g ≫ l' = (R.map l ≫ e) ≫ m)
    (hb : R.map b.hom ≫ f' ≫ g' = f ≫ g ≫ b'.hom) :
    f' ≫ g' ≫ b'.inv ≫ l' = (R.map (b.inv ≫ l) ≫ e) ≫ m := by
  rw [← cancel_epi (R.map b.hom), reassoc_of% hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at hl ⊢
  rw [hl, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphisms `T(F, G) (x ⊠ y) ≅ F x ⊠ G y` as one of pairings. -/
def mapIso (F : X ⟶ X') (G : Y ⟶ Y') :
    Multi.pushObj (T.map (F ×ₘ G)) (pairing d X Y) ≅
      (pairing d X' Y').reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G)) :=
  Multi.isoMk (NatIso.ofComponents (fun i => d.boxMap F G i.1 i.2)
      fun {i j} f => d.boxMap_natural F G f.1 f.2) <| by
    let := d.boxLinear
    have hl : ∀ (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ),
        (d.boxMap F G (x ⊙ᵣ c) y).hom ≫
            ((d.box X' Y').functor.map (δᵣ F.functor x c)).app (G.functor.obj y) ≫
              ((lineators d X' Y').lin (F.functor.obj x) (G.functor.obj y) c).hom =
          ((T.map (F ×ₘ G)).functor.map ((lineators d X Y).lin x y c).hom ≫
            δᵣ (T.map (F ×ₘ G)).functor _ c) ≫ (d.boxMap F G x y).hom ⊵ᵣ c := fun x y c =>
      (d.boxMap_lineator F G (unmop c) x y).symm.trans (Category.assoc _ _ _).symm
    rintro (_ | _) ⟨x, y⟩ c
    · change (d.boxMap F G (x ⊙ᵣ c) y).hom ≫
          (((d.box X' Y').functor.map (δᵣ F.functor x c)).app (G.functor.obj y) ≫
            ((d.box X' Y').functor.obj (F.functor.obj x ⊙ᵣ c)).map (𝟙 (G.functor.obj y))) ≫
              ((lineators d X' Y').lin (F.functor.obj x) (G.functor.obj y) c).hom = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact hl x y c
    · change (d.boxMap F G x (y ⊙ᵣ c)).hom ≫
          (((d.box X' Y').functor.map (𝟙 (F.functor.obj x))).app (G.functor.obj (y ⊙ᵣ c)) ≫
            ((d.box X' Y').functor.obj (F.functor.obj x)).map (δᵣ G.functor y c)) ≫
              ((lineators d X' Y').linSnd (F.functor.obj x) (G.functor.obj y) c).hom =
        ((T.map (F ×ₘ G)).functor.map ((lineators d X Y).linSnd x y c).hom ≫
          δᵣ (T.map (F ×ₘ G)).functor _ c) ≫ (d.boxMap F G x y).hom ⊵ᵣ c
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact comm_inv_comp _ ((lineators d X Y).bal x c y) _ (hl x y c)
        (d.boxMap_balancing F G x (unmop c) y)

/-- The values of the homomorphism as chosen products. -/
def products : Products.{w, v, u} k Bᴹᵒᵖ :=
  ⟨fun X Y => T.obj (X, Y), pairing d, isUniversal d⟩

end Pairing

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable (P : Products.{w, v, u} k Bᴹᵒᵖ)
  {X X' X'' Y Y' Y'' : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- The comparison of the product with a chosen one. -/
def comparison (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    T.obj (X, Y) ⟶ P.obj X Y :=
  ((isUniversal d X Y).lifts (P.pairing X Y) (P.isUniversal X Y).crossed).choose

/-- The comparison takes `x ⊠ y` to `x ⊠ y`. -/
def comparisonIso (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    Multi.pushObj (comparison d P X Y) (pairing d X Y) ≅ P.pairing X Y :=
  ((isUniversal d X Y).lifts (P.pairing X Y) (P.isUniversal X Y).crossed).choose_spec.some

/-- The comparison is an equivalence. -/
def equivalence (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    Bicategory.Equivalence (T.obj (X, Y)) (P.obj X Y) :=
  let hl := (P.isUniversal X Y).lifts (pairing d X Y) (isUniversal d X Y).crossed
  let i := hl.choose_spec.some
  let j := comparisonIso d P X Y
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := comparison d P X Y) (g := hl.choose)
    ((isUniversal d X Y).dense.liftIso (Multi.pushId _ ≪≫ i.symm ≪≫
      (Multi.push hl.choose).mapIso j.symm ≪≫ (Multi.pushComp _ _ _).symm))
    ((P.isUniversal X Y).dense.liftIso (Multi.pushComp _ _ _ ≪≫
      (Multi.push (comparison d P X Y)).mapIso i ≪≫ j ≪≫ (Multi.pushId _).symm))

/-- The comparisons commute with the products of module functors. -/
def comparisonNat (F : X ⟶ X') (G : Y ⟶ Y') :
    T.map (F ×ₘ G) ≫ comparison d P X' Y' ≅ comparison d P X Y ≫ P.tensorHom F G :=
  (isUniversal d X Y).dense.liftIso
    (Multi.pushComp _ _ _ ≪≫ (Multi.push (comparison d P X' Y')).mapIso (mapIso d F G) ≪≫
      Multi.pushReindex _ _ _ ≪≫ Multi.reindexIso _ (comparisonIso d P X' Y') ≪≫
        (P.tensorHomIso F G).symm ≪≫
          (Multi.push (P.tensorHom F G)).mapIso (comparisonIso d P X Y).symm ≪≫
            (Multi.pushComp _ _ _).symm)

/-- The comparison on `x ⊠ y`. -/
def point (x : X.carrier) (y : Y.carrier) :
    (comparison d P X Y).functor.obj (boxObj (d.box X Y) x y) ≅ P.pure x y :=
  Multi.appIso (comparisonIso d P X Y) (x, y)

/-- The comparison on `x ⊠ y` is natural. -/
@[reassoc]
theorem point_natural {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    (comparison d P X Y).functor.map (boxHom (d.box X Y).functor f g) ≫ (point d P x' y').hom =
      (point d P x y).hom ≫ P.pureHom f g :=
  (comparisonIso d P X Y).hom.nat.naturality (X := (x, y)) (Y := (x', y')) (f, g)

/-- The naturality square of the comparisons on `x ⊠ y`. -/
@[reassoc]
theorem comparisonNat_app (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (comparisonNat d P F G).hom.1.app (boxObj (d.box X Y) x y) ≫
        (P.tensorHom F G).functor.map (point d P x y).hom ≫ (P.boxMap F G x y).hom =
      (comparison d P X' Y').functor.map (d.boxMap F G x y).hom ≫
        (point d P (F.functor.obj x) (G.functor.obj y)).hom := by
  have h : (comparisonNat d P F G).hom.1.app (boxObj (d.box X Y) x y) =
      (comparison d P X' Y').functor.map (d.boxMap F G x y).hom ≫
        (point d P (F.functor.obj x) (G.functor.obj y)).hom ≫ (P.boxMap F G x y).inv ≫
          (P.tensorHom F G).functor.map (point d P x y).inv := by
    refine ((isUniversal d X Y).dense.lift_app _ (x, y)).trans ?_
    change 𝟙 _ ≫ (comparison d P X' Y').functor.map (d.boxMap F G x y).hom ≫ 𝟙 _ ≫
      (point d P (F.functor.obj x) (G.functor.obj y)).hom ≫ (P.boxMap F G x y).inv ≫
        (P.tensorHom F G).functor.map (point d P x y).inv ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  rw [h]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

/-- The naturality squares commute with the products of module transformations. -/
theorem comparisonNat_natural {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F') (θ : G ⟶ G') :
    T.map₂ (η ×ₘ θ) ▷ comparison d P X' Y' ≫ (comparisonNat d P F' G').hom =
      (comparisonNat d P F G).hom ≫ comparison d P X Y ◁ P.tensorHom₂ η θ := by
  refine (isUniversal d X Y).dense.hom_ext fun i => ?_
  change (comparison d P X' Y').functor.map
        ((T.map₂ (η ×ₘ θ)).1.app (boxObj (d.box X Y) i.1 i.2)) ≫
        (comparisonNat d P F' G').hom.1.app (boxObj (d.box X Y) i.1 i.2) =
      (comparisonNat d P F G).hom.1.app (boxObj (d.box X Y) i.1 i.2) ≫
        (P.tensorHom₂ η θ).1.app ((comparison d P X Y).functor.obj (boxObj (d.box X Y) i.1 i.2))
  rw [← cancel_mono ((P.tensorHom F' G').functor.map (point d P i.1 i.2).hom ≫
    (P.boxMap F' G' i.1 i.2).hom)]
  simp only [Category.assoc]
  rw [comparisonNat_app, ← NatTrans.naturality_assoc, P.tensorHom₂_app, comparisonNat_app_assoc,
    ← point_natural, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, d.boxMap_map₂]

/-- The naturality squares commute with the comparisons of identities. -/
theorem comparisonNat_id (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    (comparisonNat d P (𝟙 X) (𝟙 Y)).hom ≫ comparison d P X Y ◁ (P.tensorId X Y).hom =
      (T.mapId (X, Y)).hom ▷ comparison d P X Y ≫ (λ_ (comparison d P X Y)).hom ≫
        (ρ_ (comparison d P X Y)).inv := by
  refine (isUniversal d X Y).dense.hom_ext fun i => ?_
  change (comparisonNat d P (𝟙 X) (𝟙 Y)).hom.1.app (boxObj (d.box X Y) i.1 i.2) ≫
        (P.tensorId X Y).hom.1.app
          ((comparison d P X Y).functor.obj (boxObj (d.box X Y) i.1 i.2)) =
      (comparison d P X Y).functor.map ((T.mapId (X, Y)).hom.1.app (boxObj (d.box X Y) i.1 i.2)) ≫
        𝟙 _ ≫ 𝟙 _
  have h : (P.tensorId X Y).hom.1.app
        ((comparison d P X Y).functor.obj (boxObj (d.box X Y) i.1 i.2)) ≫
          (point d P i.1 i.2).hom =
      (P.tensorHom (𝟙 X) (𝟙 Y)).functor.map (point d P i.1 i.2).hom ≫
        (P.boxMap (𝟙 X) (𝟙 Y) i.1 i.2).hom :=
    ((P.tensorId X Y).hom.1.naturality (point d P i.1 i.2).hom).symm.trans
      (congrArg (_ ≫ ·) (P.tensorId_app i.1 i.2))
  rw [← cancel_mono (point d P i.1 i.2).hom, Category.assoc, h, comparisonNat_app, d.boxMap_id,
    Category.comp_id, Category.comp_id]
  rfl

/-- The naturality squares commute with the comparisons of composites. -/
theorem comparisonNat_comp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') :
    (comparisonNat d P (F ≫ F') (G ≫ G')).hom ≫
        comparison d P X Y ◁ (P.tensorComp F F' G G').hom =
      (T.mapComp (F ×ₘ G) (F' ×ₘ G')).hom ▷ comparison d P X'' Y'' ≫ (α_ _ _ _).hom ≫
        T.map (F ×ₘ G) ◁ (comparisonNat d P F' G').hom ≫ (α_ _ _ _).inv ≫
          (comparisonNat d P F G).hom ▷ P.tensorHom F' G' ≫ (α_ _ _ _).hom := by
  refine (isUniversal d X Y).dense.hom_ext fun i => ?_
  change (comparisonNat d P (F ≫ F') (G ≫ G')).hom.1.app (boxObj (d.box X Y) i.1 i.2) ≫
        (P.tensorComp F F' G G').hom.1.app
          ((comparison d P X Y).functor.obj (boxObj (d.box X Y) i.1 i.2)) =
      (comparison d P X'' Y'').functor.map
          ((T.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app (boxObj (d.box X Y) i.1 i.2)) ≫
        𝟙 _ ≫ (comparisonNat d P F' G').hom.1.app
            ((T.map (F ×ₘ G)).functor.obj (boxObj (d.box X Y) i.1 i.2)) ≫
          𝟙 _ ≫ (P.tensorHom F' G').functor.map
              ((comparisonNat d P F G).hom.1.app (boxObj (d.box X Y) i.1 i.2)) ≫ 𝟙 _
  have h₁ : (P.tensorComp F F' G G').hom.1.app
          ((comparison d P X Y).functor.obj (boxObj (d.box X Y) i.1 i.2)) ≫
        (P.tensorHom F' G').functor.map
          ((P.tensorHom F G).functor.map (point d P i.1 i.2).hom) =
      (P.tensorHom (F ≫ F') (G ≫ G')).functor.map (point d P i.1 i.2).hom ≫
        (P.tensorComp F F' G G').hom.1.app (P.pure i.1 i.2) :=
    ((P.tensorComp F F' G G').hom.1.naturality (point d P i.1 i.2).hom).symm
  have h₂ : (comparisonNat d P F' G').hom.1.app
          ((T.map (F ×ₘ G)).functor.obj (boxObj (d.box X Y) i.1 i.2)) ≫
        (P.tensorHom F' G').functor.map
          ((comparison d P X' Y').functor.map (d.boxMap F G i.1 i.2).hom) =
      (comparison d P X'' Y'').functor.map
          ((T.map (F' ×ₘ G')).functor.map (d.boxMap F G i.1 i.2).hom) ≫
        (comparisonNat d P F' G').hom.1.app
          (boxObj (d.box X' Y') (F.functor.obj i.1) (G.functor.obj i.2)) :=
    ((comparisonNat d P F' G').hom.1.naturality (d.boxMap F G i.1 i.2).hom).symm
  have h₃ := congrArg (P.tensorHom F' G').functor.map (comparisonNat_app d P F G i.1 i.2)
  simp only [Functor.map_comp] at h₃
  have h₄ := congrArg (comparison d P X'' Y'').functor.map (d.boxMap_comp F F' G G' i.1 i.2)
  simp only [Functor.map_comp] at h₄
  simp only [Category.id_comp, Category.comp_id]
  rw [← cancel_mono ((P.tensorHom F' G').functor.map
      ((P.tensorHom F G).functor.map (point d P i.1 i.2).hom) ≫
    (P.tensorHom F' G').functor.map (P.boxMap F G i.1 i.2).hom ≫
      (P.boxMap F' G' (F.functor.obj i.1) (G.functor.obj i.2)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, P.tensorComp_app, comparisonNat_app, reassoc_of% h₃, reassoc_of% h₂,
    comparisonNat_app, reassoc_of% h₄]
  rfl

/-- **Uniqueness**: a homomorphism that is the relative Deligne tensor product is equivalent to the
product of any chosen universal pairings. -/
def equivalenceTensor : Bicategory.Equivalence T P.tensor :=
  Pseudofunctor.equivalenceOfApp (F := T) (G := P.tensor) (fun X => equivalence d P X.1 X.2)
    (fun f => comparisonNat d P f.1 f.2) (fun η => comparisonNat_natural d P η.1 η.2)
    (fun X => comparisonNat_id d P X.1 X.2)
    fun f g => comparisonNat_comp d P f.1 g.1 f.2 g.2

end FurtherTheory.RelativeDeligne

end
