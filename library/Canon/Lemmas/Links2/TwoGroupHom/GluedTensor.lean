/-
The summands of tensor products in the category glued from invertible bimodule categories.
-/
import Canon.Published2.TwoGroupHom.Glued
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Summands of tensor products in a glued category

The component of degree `m` of a tensor product `X ⊗ Y` in the category `F.Glued` is the direct sum
of the products `X_g ⊠ Y_h` with `g h = m`. This file describes morphisms out of `X ⊗ Y`, `(X ⊗ Y) ⊗
Z` and `X ⊗ (Y ⊗ Z)` by their restrictions to the summands.

* `Glued.ι X Y p`: the inclusion of `X_g ⊠ Y_h`.
* `Glued.ιLeft X Y Z p p'`, `Glued.ιRight X Y Z q q'`: the inclusions of `(X_g ⊠ Y_h) ⊠ Z_l` and
  `X_g ⊠ (Y_h ⊠ Z_l)`.
* `Glued.desc`, `Glued.descLeft`, `Glued.descRight`: the morphisms with given restrictions.
-/

noncomputable section

namespace Published2.TwoGroupHom.Glued

open CategoryTheory CategoryTheory.Limits TensorCat

open scoped CategoryTheory.Prod

universe w v u t s

private theorem preservesBiproductsOfShape {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] (K : A ⥤ B) [K.Additive] (J : Type s) [Finite J] :
    PreservesBiproductsOfShape J K := by
  obtain ⟨_⟩ := nonempty_fintype J
  refine ⟨⟨fun {b} hb => ⟨isBilimitOfTotal _ ?_⟩⟩⟩
  have h := congrArg K.map (IsBilimit.total hb)
  rw [K.map_sum, K.map_id] at h
  exact (Finset.sum_congr rfl fun j _ => (K.map_comp _ _).symm).trans h

attribute [local instance] preservesBiproductsOfShape

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}
  {G : Type s} [Group G] {F : TwoGroupHom S G}

instance additive_obj {g h m : G} (p : g * h = m) (x : (S.toBimod (F.obj g)).carrier) :
    ((box p).obj x).Additive :=
  ((F.product p).functor.isRightExactBilinear.1 x).1

instance additive_flip_obj {g h m : G} (p : g * h = m) (y : (S.toBimod (F.obj h)).carrier) :
    ((box p).flip.obj y).Additive :=
  ((F.product p).functor.isRightExactBilinear.2 y).1

variable [Finite G] {m : G} {T : (S.toBimod (F.obj m)).carrier}

/-! ### Tensor products of two objects -/

/-- The inclusion of the summand `X_g ⊠ Y_h` in the tensor product. -/
def ι (X Y : F.Glued) {g h m : G} (p : g * h = m) :
    ((box p).obj (X g)).obj (Y h) ⟶ (tensor F).obj (X, Y) m :=
  biproduct.ι (fun p : {p : G × G // p.1 * p.2 = m} => ((box p.2).obj (X p.1.1)).obj (Y p.1.2))
    ⟨(g, h), p⟩

@[reassoc]
theorem ι_map {X X' Y Y' : F.Glued} (f : X ⟶ X') (f' : Y ⟶ Y') {g h m : G} (p : g * h = m) :
    ι X Y p ≫ (tensor F).map (f ×ₘ f') m =
      ((box p).map (f g)).app (Y h) ≫ ((box p).obj (X' g)).map (f' h) ≫ ι X' Y' p := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact biproduct.ι_map (fun p : {p : G × G // p.1 * p.2 = m} =>
    ((box p.2).map (f p.1.1)).app (Y p.1.2) ≫ ((box p.2).obj (X' p.1.1)).map (f' p.1.2)) _

@[reassoc]
theorem ι_map_id {X X' : F.Glued} (f : X ⟶ X') (Y : F.Glued) {g h m : G} (p : g * h = m) :
    ι X Y p ≫ (tensor F).map (f ×ₘ 𝟙 Y) m = ((box p).map (f g)).app (Y h) ≫ ι X' Y p := by
  refine (ι_map f (𝟙 Y) p).trans (congrArg _ ?_)
  change ((box p).obj (X' g)).map (𝟙 (Y h)) ≫ ι X' Y p = ι X' Y p
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

@[reassoc]
theorem ι_id_map (X : F.Glued) {Y Y' : F.Glued} (f : Y ⟶ Y') {g h m : G} (p : g * h = m) :
    ι X Y p ≫ (tensor F).map (𝟙 X ×ₘ f) m = ((box p).obj (X g)).map (f h) ≫ ι X Y' p := by
  refine (ι_map (𝟙 X) f p).trans ?_
  change ((box p).map (𝟙 (X g))).app (Y h) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The morphism from a tensor product with given restrictions to the summands. -/
def desc {X Y : F.Glued} (f : ∀ {g h : G} (p : g * h = m), ((box p).obj (X g)).obj (Y h) ⟶ T) :
    (tensor F).obj (X, Y) m ⟶ T :=
  biproduct.desc fun p => f p.2

theorem ι_desc {X Y : F.Glued}
    (f : ∀ {g h : G} (p : g * h = m), ((box p).obj (X g)).obj (Y h) ⟶ T) {g h : G}
    (p : g * h = m) : ι X Y p ≫ desc f = f p :=
  biproduct.ι_desc _ _

theorem hom_ext {X Y : F.Glued} {a b : (tensor F).obj (X, Y) m ⟶ T}
    (h : ∀ {g h : G} (p : g * h = m), ι X Y p ≫ a = ι X Y p ≫ b) : a = b :=
  biproduct.hom_ext' _ _ fun p => h p.2

section Additive

variable {D : Type*} [Category D] [Preadditive D] (K : (S.toBimod (F.obj m)).carrier ⥤ D)
  [K.Additive] {X Y : F.Glued} {T : D}

/-- The morphism from the image of a tensor product under an additive functor with given
restrictions to the images of the summands. -/
def mapDesc (f : ∀ {g h : G} (p : g * h = m), K.obj (((box p).obj (X g)).obj (Y h)) ⟶ T) :
    K.obj ((tensor F).obj (X, Y) m) ⟶ T :=
  (isBilimitOfPreserves K (biproduct.isBilimit _)).isColimit.desc (Cofan.mk T fun p => f p.2)

theorem map_ι_mapDesc (f : ∀ {g h : G} (p : g * h = m), K.obj (((box p).obj (X g)).obj (Y h)) ⟶ T)
    {g h : G} (p : g * h = m) : K.map (ι X Y p) ≫ mapDesc K f = f p :=
  (isBilimitOfPreserves K (biproduct.isBilimit _)).isColimit.fac
    (Cofan.mk T fun p : {p : G × G // p.1 * p.2 = m} => f p.2) ⟨⟨(g, h), p⟩⟩

theorem map_hom_ext {a b : K.obj ((tensor F).obj (X, Y) m) ⟶ T}
    (h : ∀ {g h : G} (p : g * h = m), K.map (ι X Y p) ≫ a = K.map (ι X Y p) ≫ b) : a = b :=
  (isBilimitOfPreserves K (biproduct.isBilimit _)).isColimit.hom_ext fun ⟨p⟩ => h p.2

end Additive

/-! ### Tensor products of three objects -/

section Triple

variable (X Y Z : F.Glued)

/-- The inclusion of the summand `(X_g ⊠ Y_h) ⊠ Z_l` in `(X ⊗ Y) ⊗ Z`. -/
abbrev ιLeft {g h a l m : G} (p : g * h = a) (p' : a * l = m) :
    ((box p').obj (((box p).obj (X g)).obj (Y h))).obj (Z l) ⟶
      (tensor F).obj ((tensor F).obj (X, Y), Z) m :=
  ((box p').map (ι X Y p)).app (Z l) ≫ ι _ Z p'

/-- The inclusion of the summand `X_g ⊠ (Y_h ⊠ Z_l)` in `X ⊗ (Y ⊗ Z)`. -/
abbrev ιRight {g h l b m : G} (q : h * l = b) (q' : g * b = m) :
    ((box q').obj (X g)).obj (((box q).obj (Y h)).obj (Z l)) ⟶
      (tensor F).obj (X, (tensor F).obj (Y, Z)) m :=
  ((box q').obj (X g)).map (ι Y Z q) ≫ ι X _ q'

/-- The morphism from `(X ⊗ Y) ⊗ Z` with given restrictions to the summands. -/
def descLeft (f : ∀ {g h a l : G} (p : g * h = a) (p' : a * l = m),
      ((box p').obj (((box p).obj (X g)).obj (Y h))).obj (Z l) ⟶ T) :
    (tensor F).obj ((tensor F).obj (X, Y), Z) m ⟶ T :=
  desc fun {_ l} p' => mapDesc ((box p').flip.obj (Z l)) fun p => f p p'

/-- The morphism from `X ⊗ (Y ⊗ Z)` with given restrictions to the summands. -/
def descRight (f : ∀ {g h l b : G} (q : h * l = b) (q' : g * b = m),
      ((box q').obj (X g)).obj (((box q).obj (Y h)).obj (Z l)) ⟶ T) :
    (tensor F).obj (X, (tensor F).obj (Y, Z)) m ⟶ T :=
  desc fun {g _} q' => mapDesc ((box q').obj (X g)) fun q => f q q'

variable {X Y Z}

theorem ιLeft_descLeft (f : ∀ {g h a l : G} (p : g * h = a) (p' : a * l = m),
      ((box p').obj (((box p).obj (X g)).obj (Y h))).obj (Z l) ⟶ T) {g h a l : G} (p : g * h = a)
    (p' : a * l = m) : ιLeft X Y Z p p' ≫ descLeft X Y Z f = f p p' := by
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_desc _ p')).trans ?_)
  exact map_ι_mapDesc ((box p').flip.obj (Z l)) _ p

theorem ιRight_descRight (f : ∀ {g h l b : G} (q : h * l = b) (q' : g * b = m),
      ((box q').obj (X g)).obj (((box q).obj (Y h)).obj (Z l)) ⟶ T) {g h l b : G} (q : h * l = b)
    (q' : g * b = m) : ιRight X Y Z q q' ≫ descRight X Y Z f = f q q' := by
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_desc _ q')).trans ?_)
  exact map_ι_mapDesc ((box q').obj (X g)) _ q

theorem hom_ext_left {a b : (tensor F).obj ((tensor F).obj (X, Y), Z) m ⟶ T}
    (h : ∀ {g h c l : G} (p : g * h = c) (p' : c * l = m),
      ιLeft X Y Z p p' ≫ a = ιLeft X Y Z p p' ≫ b) : a = b :=
  hom_ext fun {_ l} p' => map_hom_ext ((box p').flip.obj (Z l)) fun p => by
    simpa using h p p'

theorem hom_ext_right {a b : (tensor F).obj (X, (tensor F).obj (Y, Z)) m ⟶ T}
    (h : ∀ {g h l c : G} (q : h * l = c) (q' : g * c = m),
      ιRight X Y Z q q' ≫ a = ιRight X Y Z q q' ≫ b) : a = b :=
  hom_ext fun {g _} q' => map_hom_ext ((box q').obj (X g)) fun q => by
    simpa using h q q'

@[reassoc]
theorem ιLeft_map {X' Y' Z' : F.Glued} (f : X ⟶ X') (f' : Y ⟶ Y') (f'' : Z ⟶ Z') {g h a l m : G}
    (p : g * h = a) (p' : a * l = m) :
    ιLeft X Y Z p p' ≫ (tensor F).map ((tensor F).map (f ×ₘ f') ×ₘ f'') m =
      ((box p').map (((box p).map (f g)).app (Y h) ≫ ((box p).obj (X' g)).map (f' h))).app (Z l) ≫
        ((box p').obj (((box p).obj (X' g)).obj (Y' h))).map (f'' l) ≫ ιLeft X' Y' Z' p p' := by
  rw [ιLeft, Category.assoc, ι_map, ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    ι_map, ← Category.assoc (((box p).map (f g)).app (Y h)), Functor.map_comp, NatTrans.comp_app,
    Category.assoc, NatTrans.naturality_assoc]

@[reassoc]
theorem ιRight_map {X' Y' Z' : F.Glued} (f : X ⟶ X') (f' : Y ⟶ Y') (f'' : Z ⟶ Z') {g h l b m : G}
    (q : h * l = b) (q' : g * b = m) :
    ιRight X Y Z q q' ≫ (tensor F).map (f ×ₘ (tensor F).map (f' ×ₘ f'')) m =
      ((box q').map (f g)).app (((box q).obj (Y h)).obj (Z l)) ≫
        ((box q').obj (X' g)).map
          (((box q).map (f' h)).app (Z l) ≫ ((box q).obj (Y' h)).map (f'' l)) ≫
            ιRight X' Y' Z' q q' := by
  rw [ιRight, Category.assoc, ι_map, NatTrans.naturality_assoc, ← Category.assoc
    (((box q').obj (X' g)).map _), ← Functor.map_comp, ι_map,
    ← Category.assoc (((box q).map (f' h)).app (Z l)), Functor.map_comp, Category.assoc]

end Triple

end Published2.TwoGroupHom.Glued

end
