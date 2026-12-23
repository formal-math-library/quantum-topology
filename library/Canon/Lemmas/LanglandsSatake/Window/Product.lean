import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Associative products along windows

For categories `S a b` indexed by pairs of natural numbers, a product sends `S b c × S a b` to
`S a c` and has an associativity isomorphism satisfying the pentagon.  The modules on the spaces of
relations between two windows of lattices, with the push-forward along composition of relations,
are of this kind.  This file sets up the whiskering lemmas used to build a monoidal category from
such a product.
-/

universe v u

open CategoryTheory

namespace LanglandsSatake.Window

/-- An associative product of categories indexed by pairs of natural numbers. -/
structure Product (S : ℕ → ℕ → Type u) [∀ a b, Category.{v} (S a b)] where
  /-- The product. -/
  tensor (a b c : ℕ) : S b c ⥤ S a b ⥤ S a c
  /-- The associativity isomorphism. -/
  assoc (a b c d : ℕ) (X : S c d) (Y : S b c) (Z : S a b) :
    ((tensor a b d).obj (((tensor b c d).obj X).obj Y)).obj Z ≅
      ((tensor a c d).obj X).obj (((tensor a b c).obj Y).obj Z)
  assoc_naturality_left (a b c d : ℕ) {X X' : S c d} (f : X ⟶ X') (Y : S b c) (Z : S a b) :
    ((tensor a b d).map (((tensor b c d).map f).app Y)).app Z ≫ (assoc a b c d X' Y Z).hom =
      (assoc a b c d X Y Z).hom ≫ ((tensor a c d).map f).app _
  assoc_naturality_middle (a b c d : ℕ) (X : S c d) {Y Y' : S b c} (g : Y ⟶ Y') (Z : S a b) :
    ((tensor a b d).map (((tensor b c d).obj X).map g)).app Z ≫ (assoc a b c d X Y' Z).hom =
      (assoc a b c d X Y Z).hom ≫ ((tensor a c d).obj X).map (((tensor a b c).map g).app Z)
  assoc_naturality_right (a b c d : ℕ) (X : S c d) (Y : S b c) {Z Z' : S a b} (h : Z ⟶ Z') :
    ((tensor a b d).obj (((tensor b c d).obj X).obj Y)).map h ≫ (assoc a b c d X Y Z').hom =
      (assoc a b c d X Y Z).hom ≫ ((tensor a c d).obj X).map (((tensor a b c).obj Y).map h)
  pentagon (a b c d e : ℕ) (X : S d e) (Y : S c d) (Z : S b c) (V : S a b) :
    ((tensor a b e).map (assoc b c d e X Y Z).hom).app V ≫
        (assoc a b d e X (((tensor b c d).obj Y).obj Z) V).hom ≫
          ((tensor a d e).obj X).map (assoc a b c d Y Z V).hom =
      (assoc a b c e (((tensor c d e).obj X).obj Y) Z V).hom ≫
        (assoc a c d e X Y (((tensor a b c).obj Z).obj V)).hom

namespace Product

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (W : Product S) {a b c d e : ℕ}

/-- The product of two objects. -/
abbrev prod (X : S b c) (Y : S a b) : S a c :=
  ((W.tensor a b c).obj X).obj Y

/-- The product with a map on the left. -/
abbrev wr {X X' : S b c} (f : X ⟶ X') (Y : S a b) : W.prod X Y ⟶ W.prod X' Y :=
  ((W.tensor a b c).map f).app Y

/-- The product with a map on the right. -/
abbrev wl (X : S b c) {Y Y' : S a b} (g : Y ⟶ Y') : W.prod X Y ⟶ W.prod X Y' :=
  ((W.tensor a b c).obj X).map g

/-- The product of an isomorphism with an object. -/
abbrev wrIso {X X' : S b c} (f : X ≅ X') (Y : S a b) : W.prod X Y ≅ W.prod X' Y :=
  ((W.tensor a b c).mapIso f).app Y

/-- The product of an object with an isomorphism. -/
abbrev wlIso (X : S b c) {Y Y' : S a b} (g : Y ≅ Y') : W.prod X Y ≅ W.prod X Y' :=
  ((W.tensor a b c).obj X).mapIso g

@[simp]
theorem wrIso_hom {X X' : S b c} (f : X ≅ X') (Y : S a b) : (W.wrIso f Y).hom = W.wr f.hom Y := rfl

@[simp]
theorem wrIso_inv {X X' : S b c} (f : X ≅ X') (Y : S a b) : (W.wrIso f Y).inv = W.wr f.inv Y := rfl

@[simp]
theorem wlIso_hom (X : S b c) {Y Y' : S a b} (g : Y ≅ Y') : (W.wlIso X g).hom = W.wl X g.hom := rfl

@[simp]
theorem wlIso_inv (X : S b c) {Y Y' : S a b} (g : Y ≅ Y') : (W.wlIso X g).inv = W.wl X g.inv := rfl

@[reassoc]
theorem wr_comp {X X' X'' : S b c} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : S a b) :
    W.wr (f ≫ f') Y = W.wr f Y ≫ W.wr f' Y := by
  simp [wr]

@[reassoc]
theorem wl_comp (X : S b c) {Y Y' Y'' : S a b} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    W.wl X (g ≫ g') = W.wl X g ≫ W.wl X g' :=
  Functor.map_comp _ _ _

theorem wr_id (X : S b c) (Y : S a b) : W.wr (𝟙 X) Y = 𝟙 (W.prod X Y) := by
  simp [wr]

theorem wl_id (X : S b c) (Y : S a b) : W.wl X (𝟙 Y) = 𝟙 (W.prod X Y) :=
  Functor.map_id _ _

@[reassoc]
theorem wr_hom_inv {X X' : S b c} (f : X ≅ X') (Y : S a b) :
    W.wr f.hom Y ≫ W.wr f.inv Y = 𝟙 _ := by
  rw [← W.wr_comp, Iso.hom_inv_id, W.wr_id]

@[reassoc]
theorem wr_inv_hom {X X' : S b c} (f : X ≅ X') (Y : S a b) :
    W.wr f.inv Y ≫ W.wr f.hom Y = 𝟙 _ := by
  rw [← W.wr_comp, Iso.inv_hom_id, W.wr_id]

@[reassoc]
theorem wl_hom_inv (X : S b c) {Y Y' : S a b} (g : Y ≅ Y') :
    W.wl X g.hom ≫ W.wl X g.inv = 𝟙 _ := by
  rw [← W.wl_comp, Iso.hom_inv_id, W.wl_id]

@[reassoc]
theorem wl_inv_hom (X : S b c) {Y Y' : S a b} (g : Y ≅ Y') :
    W.wl X g.inv ≫ W.wl X g.hom = 𝟙 _ := by
  rw [← W.wl_comp, Iso.inv_hom_id, W.wl_id]

/-- Whiskering an inverse twice on the left cancels. -/
@[reassoc]
theorem wl_wl_hom_inv (X : S c d) (V : S b c) {Y Y' : S a b} (g : Y ≅ Y') :
    W.wl X (W.wl V g.hom) ≫ W.wl X (W.wl V g.inv) = 𝟙 _ := by
  rw [← W.wl_comp, W.wl_hom_inv, W.wl_id]

@[reassoc]
theorem exchange {X X' : S b c} (f : X ⟶ X') {Y Y' : S a b} (g : Y ⟶ Y') :
    W.wl X g ≫ W.wr f Y' = W.wr f Y ≫ W.wl X' g :=
  ((W.tensor a b c).map f).naturality g

@[reassoc]
theorem assoc_nat₁ {X X' : S c d} (f : X ⟶ X') (Y : S b c) (Z : S a b) :
    W.wr (W.wr f Y) Z ≫ (W.assoc a b c d X' Y Z).hom =
      (W.assoc a b c d X Y Z).hom ≫ W.wr f (W.prod Y Z) :=
  W.assoc_naturality_left a b c d f Y Z

@[reassoc]
theorem assoc_nat₂ (X : S c d) {Y Y' : S b c} (g : Y ⟶ Y') (Z : S a b) :
    W.wr (W.wl X g) Z ≫ (W.assoc a b c d X Y' Z).hom =
      (W.assoc a b c d X Y Z).hom ≫ W.wl X (W.wr g Z) :=
  W.assoc_naturality_middle a b c d X g Z

@[reassoc]
theorem assoc_nat₃ (X : S c d) (Y : S b c) {Z Z' : S a b} (h : Z ⟶ Z') :
    W.wl (W.prod X Y) h ≫ (W.assoc a b c d X Y Z').hom =
      (W.assoc a b c d X Y Z).hom ≫ W.wl X (W.wl Y h) :=
  W.assoc_naturality_right a b c d X Y h

@[reassoc]
theorem assoc_pentagon (X : S d e) (Y : S c d) (Z : S b c) (V : S a b) :
    W.wr (W.assoc b c d e X Y Z).hom V ≫ (W.assoc a b d e X (W.prod Y Z) V).hom ≫
        W.wl X (W.assoc a b c d Y Z V).hom =
      (W.assoc a b c e (W.prod X Y) Z V).hom ≫ (W.assoc a c d e X Y (W.prod Z V)).hom :=
  W.pentagon a b c d e X Y Z V

end Product

end LanglandsSatake.Window
