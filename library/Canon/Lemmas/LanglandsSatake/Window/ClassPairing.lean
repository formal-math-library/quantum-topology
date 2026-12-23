import Canon.Lemmas.LanglandsSatake.Window.Pairing
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Pairings from a category with an associative product

Suppose the windows map into one category with a bifunctor `⊠` and an associativity map
`X ⊠ (Y ⊠ Z) → (X ⊠ Y) ⊠ Z` satisfying the pentagon, and that for each triple of windows a set
of maps `Z → X ⊠ Y` is singled out, closed under composition with the maps of the windows. These
maps are the classes of a pairing, whose composites are the composites in the category.

## Main definitions

* `LanglandsSatake.Window.ClassCategory`, `LanglandsSatake.Window.ClassCategory.pairing`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

/-- A category with an associative product receiving the windows, and the maps into products
that are classes. -/
structure ClassCategory (S : ℕ → ℕ → Type u) [∀ a b, Category.{v} (S a b)] (G : Type u')
    [Category.{v'} G] where
  /-- The product. -/
  prod : G ⥤ G ⥤ G
  /-- The associativity map. -/
  assoc : bifunctorComp₂₃ prod prod ⟶ bifunctorComp₁₂ prod prod
  pentagon (X Y Z V : G) :
    (prod.obj X).map (((assoc.app Y).app Z).app V) ≫
        ((assoc.app X).app ((prod.obj Y).obj Z)).app V ≫
          (prod.map (((assoc.app X).app Y).app Z)).app V =
      ((assoc.app X).app Y).app ((prod.obj Z).obj V) ≫
        ((assoc.app ((prod.obj X).obj Y)).app Z).app V
  /-- The image of a window. -/
  incl (a b : ℕ) : S a b ⥤ G
  /-- The maps that are classes. -/
  classes {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) :
    Set ((incl a c).obj Z ⟶ (prod.obj ((incl b c).obj X)).obj ((incl a b).obj Y))
  comp_mem {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z)
    {p : (incl a c).obj Z ⟶ (prod.obj ((incl b c).obj X)).obj ((incl a b).obj Y)}
    (hp : p ∈ classes Z X Y) : (incl a c).map f ≫ p ∈ classes Z' X Y
  mem_comp_left {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y : S a b} (f : X ⟶ X')
    {p : (incl a c).obj Z ⟶ (prod.obj ((incl b c).obj X)).obj ((incl a b).obj Y)}
    (hp : p ∈ classes Z X Y) : p ≫ (prod.map ((incl b c).map f)).app _ ∈ classes Z X' Y
  mem_comp_right {a b c : ℕ} {Z : S a c} {X : S b c} {Y Y' : S a b} (g : Y ⟶ Y')
    {p : (incl a c).obj Z ⟶ (prod.obj ((incl b c).obj X)).obj ((incl a b).obj Y)}
    (hp : p ∈ classes Z X Y) : p ≫ (prod.obj _).map ((incl a b).map g) ∈ classes Z X Y'

namespace ClassCategory

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {G : Type u'} [Category.{v'} G]
  (M : ClassCategory S G)

/-- A map times an object. -/
abbrev wr {X X' : G} (f : X ⟶ X') (Y : G) :
    (M.prod.obj X).obj Y ⟶ (M.prod.obj X').obj Y :=
  (M.prod.map f).app Y

/-- An object times a map. -/
abbrev wl (X : G) {Y Y' : G} (g : Y ⟶ Y') :
    (M.prod.obj X).obj Y ⟶ (M.prod.obj X).obj Y' :=
  (M.prod.obj X).map g

/-- The associativity map at three objects. -/
abbrev α (X Y Z : G) :
    (M.prod.obj X).obj ((M.prod.obj Y).obj Z) ⟶ (M.prod.obj ((M.prod.obj X).obj Y)).obj Z :=
  ((M.assoc.app X).app Y).app Z

@[reassoc]
theorem exchange {X X' Y Y' : G} (f : X ⟶ X') (g : Y ⟶ Y') :
    M.wl X g ≫ M.wr f Y' = M.wr f Y ≫ M.wl X' g :=
  (M.prod.map f).naturality g

@[reassoc]
theorem α_nat₁ {X X' : G} (f : X ⟶ X') (Y Z : G) :
    M.wr f ((M.prod.obj Y).obj Z) ≫ M.α X' Y Z = M.α X Y Z ≫ M.wr (M.wr f Y) Z :=
  congr_app (congr_app (M.assoc.naturality f) Y) Z

@[reassoc]
theorem α_nat₂ (X : G) {Y Y' : G} (g : Y ⟶ Y') (Z : G) :
    M.wl X (M.wr g Z) ≫ M.α X Y' Z = M.α X Y Z ≫ M.wr (M.wl X g) Z :=
  congr_app ((M.assoc.app X).naturality g) Z

@[reassoc]
theorem α_nat₃ (X Y : G) {Z Z' : G} (h : Z ⟶ Z') :
    M.wl X (M.wl Y h) ≫ M.α X Y Z' = M.α X Y Z ≫ M.wl ((M.prod.obj X).obj Y) h :=
  ((M.assoc.app X).app Y).naturality h

@[reassoc]
theorem wr_comp {X X' X'' : G} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : G) :
    M.wr (f ≫ f') Y = M.wr f Y ≫ M.wr f' Y := by
  simp [wr]

@[reassoc]
theorem wl_comp (X : G) {Y Y' Y'' : G} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    M.wl X (g ≫ g') = M.wl X g ≫ M.wl X g' :=
  Functor.map_comp _ _ _

@[reassoc]
theorem α_pentagon (X Y Z V : G) :
    M.wl X (M.α Y Z V) ≫ M.α X ((M.prod.obj Y).obj Z) V ≫ M.wr (M.α X Y Z) V =
      M.α X Y ((M.prod.obj Z).obj V) ≫ M.α ((M.prod.obj X).obj Y) Z V :=
  M.pentagon X Y Z V

/-- **The pairing of a class category.** -/
def pairing : Pairing S where
  Two Z X Y := {p // p ∈ M.classes Z X Y}
  Three {a b c d} Z A B C := (M.incl a d).obj Z ⟶ (M.prod.obj ((M.prod.obj
    ((M.incl c d).obj A)).obj ((M.incl b c).obj B))).obj ((M.incl a b).obj C)
  Four {a b c d e} Z A B C D := (M.incl a e).obj Z ⟶ (M.prod.obj ((M.prod.obj ((M.prod.obj
    ((M.incl d e).obj A)).obj ((M.incl c d).obj B))).obj ((M.incl b c).obj C))).obj
      ((M.incl a b).obj D)
  pre f p := ⟨_, M.comp_mem f p.2⟩
  postL f p := ⟨_, M.mem_comp_left f p.2⟩
  postR g p := ⟨_, M.mem_comp_right g p.2⟩
  pre₃ f p := (M.incl _ _).map f ≫ p
  post₁ f p := p ≫ M.wr (M.wr ((M.incl _ _).map f) _) _
  post₂ f p := p ≫ M.wr (M.wl _ ((M.incl _ _).map f)) _
  post₃ f p := p ≫ M.wl _ ((M.incl _ _).map f)
  pre₄ f p := (M.incl _ _).map f ≫ p
  compL p q := p.1 ≫ M.wr q.1 _
  compR p q := p.1 ≫ M.wl _ q.1 ≫ M.α _ _ _
  comp₁ p q := p ≫ M.wr (M.wr q.1 _) _
  comp₂ p q := p ≫ M.wr (M.wl _ q.1 ≫ M.α _ _ _) _
  comp₃ p q := p ≫ M.wl _ q.1 ≫ M.α _ _ _
  compL₄ p q := p.1 ≫ M.wr q _
  compR₄ p q := p.1 ≫ M.wl _ q ≫ M.α _ _ _ ≫ M.wr (M.α _ _ _) _
  pre_comp f g p := Subtype.ext (by simp)
  pre_id p := Subtype.ext (by simp)
  postL_comp f g p := Subtype.ext (by simp)
  postR_comp f g p := Subtype.ext (by simp)
  postL_id p := Subtype.ext (by simp)
  postR_id p := Subtype.ext (by simp)
  pre_postL f g p := Subtype.ext (by simp)
  pre_postR f g p := Subtype.ext (by simp)
  postL_postR f g p := Subtype.ext (by simp [M.exchange])
  pre₃_comp f g p := by simp
  pre₃_id p := by simp
  pre₃_post₁ f g p := by simp
  pre₃_post₂ f g p := by simp
  pre₃_post₃ f g p := by simp
  pre₄_comp f g p := by simp
  compL_pre f p q := by simp
  compR_pre f p q := by simp
  compL_postL g p q := by simp [M.wr_comp]
  compR_postR g p q := by simp [M.wl_comp]
  compL_post₁ g p q := by simp [M.wr_comp]
  compL_post₂ g p q := by simp [M.wr_comp]
  compL_post₃ g p q := by simp [M.exchange]
  compR_post₁ g p q := by
    simp only [Category.assoc]
    rw [← M.α_nat₁, M.exchange_assoc]
  compR_post₂ g p q := by simp [M.wl_comp, ← M.α_nat₂]
  compR_post₃ g p q := by simp [M.wl_comp, ← M.α_nat₃]
  comp₁_pre f p q := by simp
  comp₂_pre f p q := by simp
  comp₃_pre f p q := by simp
  compL₄_pre f p q := by simp
  compR₄_pre f p q := by simp
  compL₄_postL g p q := by simp [M.wr_comp]
  compR₄_postR g p q := by simp [M.wl_comp]
  comp₁_compL p q r := by simp [M.wr_comp]
  comp₂_compL p q r := by simp [M.wr_comp]
  comp₂_compR p q r := by
    simp only [M.wr_comp, M.wl_comp, Category.assoc]
    rw [← M.α_nat₂_assoc]
  comp₃_compR p q r := by
    simp only [M.wl_comp, Category.assoc]
    rw [← M.α_nat₃_assoc, M.α_pentagon]
  comp₁_compR p q r := by
    simp only [Category.assoc]
    rw [← M.α_nat₁, ← M.exchange_assoc]

end ClassCategory

end LanglandsSatake.Window
