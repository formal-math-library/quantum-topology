/-
Linear Gray categories from 2-categories with whiskerings and their products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Box
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Linear Gray categories from whiskerings and products

This is the form in which new linear Gray categories are constructed: 2-categories given by their
whiskerings, products `f ⊠ g` of 1- and 2-morphisms, and a comparison of products with composition.
The laws that hold only up to equalities of 1-morphisms are equalities of 2-morphisms with their
ends (`TwoCatCore.total`).

* `FurtherProofs.GrayCategories.GrayCore k ι`: the data and their laws.
* `FurtherProofs.GrayCategories.GrayCore.toGrayBox`: the products of the linear Gray category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

/-- A linear Gray category given by 2-categories with whiskerings, the products of 1-morphisms and
of 2-morphisms, and their comparison with composition. -/
structure GrayCore (k : Type w) [Field k] (ι : Type) where
  /-- The 2-category of morphisms from `i` to `j`. -/
  hom (i j : ι) : TwoCatCore.{w, u} k
  /-- The unit of an object. -/
  unit (i : ι) : (hom i i).Obj
  /-- The product of objects. -/
  tensor {i j l : ι} : (hom i j).Obj → (hom j l).Obj → (hom i l).Obj
  /-- The product of 1-morphisms. -/
  box {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj} (f : (hom i j).Hom x x')
    (g : (hom j l).Hom y y') : (hom i l).Hom (tensor x y) (tensor x' y')
  /-- The product of 2-morphisms. -/
  map {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj} {f f' : (hom i j).Hom x x'}
    {g g' : (hom j l).Hom y y'} (α : f ⟶ f') (β : g ⟶ g') : box f g ⟶ box f' g'
  /-- Products of identities are identities. -/
  map_id {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj} (f : (hom i j).Hom x x')
    (g : (hom j l).Hom y y') : map (𝟙 f) (𝟙 g) = 𝟙 (box f g)
  /-- Products respect composition of 2-morphisms. -/
  map_comp {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj}
    {f f' f'' : (hom i j).Hom x x'} {g g' g'' : (hom j l).Hom y y'} (α : f ⟶ f') (α' : f' ⟶ f'')
    (β : g ⟶ g') (β' : g' ⟶ g'') : map (α ≫ α') (β ≫ β') = map α β ≫ map α' β'
  /-- Products are additive on the left. -/
  map_add_left {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj}
    {f f' : (hom i j).Hom x x'} {g g' : (hom j l).Hom y y'} (α α' : f ⟶ f') (β : g ⟶ g') :
    map (α + α') β = map α β + map α' β
  /-- Products are additive on the right. -/
  map_add_right {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj}
    {f f' : (hom i j).Hom x x'} {g g' : (hom j l).Hom y y'} (α : f ⟶ f') (β β' : g ⟶ g') :
    map α (β + β') = map α β + map α β'
  /-- Products are homogeneous on the left. -/
  map_smul_left {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj}
    {f f' : (hom i j).Hom x x'} {g g' : (hom j l).Hom y y'} (c : k) (α : f ⟶ f') (β : g ⟶ g') :
    map (c • α) β = c • map α β
  /-- Products are homogeneous on the right. -/
  map_smul_right {i j l : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj}
    {f f' : (hom i j).Hom x x'} {g g' : (hom j l).Hom y y'} (c : k) (α : f ⟶ f') (β : g ⟶ g') :
    map α (c • β) = c • map α β
  /-- Products of identities of objects are identities. -/
  box_one {i j l : ι} (x : (hom i j).Obj) (y : (hom j l).Obj) :
    box ((hom i j).one x) ((hom j l).one y) = (hom i l).one (tensor x y)
  /-- The comparison of a composite of products with the product of composites. -/
  comp {i j l : ι} {x x' x'' : (hom i j).Obj} {y y' y'' : (hom j l).Obj} (f : (hom i j).Hom x x')
    (g : (hom j l).Hom y y') (f' : (hom i j).Hom x' x'') (g' : (hom j l).Hom y' y'') :
    (hom i l).mul (box f g) (box f' g') ≅ box ((hom i j).mul f f') ((hom j l).mul g g')
  /-- The comparison is natural. -/
  comp_natural {i j l : ι} {x x' x'' : (hom i j).Obj} {y y' y'' : (hom j l).Obj}
    {f₁ f₂ : (hom i j).Hom x x'} {g₁ g₂ : (hom j l).Hom y y'} {f₁' f₂' : (hom i j).Hom x' x''}
    {g₁' g₂' : (hom j l).Hom y' y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) (α' : f₁' ⟶ f₂')
    (β' : g₁' ⟶ g₂') :
    ((hom i l).right (map α β) (box f₁' g₁') ≫ (hom i l).left (box f₂ g₂) (map α' β')) ≫
        (comp f₂ g₂ f₂' g₂').hom =
      (comp f₁ g₁ f₁' g₁').hom ≫ map ((hom i j).right α f₁' ≫ (hom i j).left f₂ α')
        ((hom j l).right β g₁' ≫ (hom j l).left g₂ β')
  /-- The comparison is associative. -/
  comp_assoc {i j l : ι} {x x' x'' x''' : (hom i j).Obj} {y y' y'' y''' : (hom j l).Obj}
    (f : (hom i j).Hom x x') (g : (hom j l).Hom y y') (f' : (hom i j).Hom x' x'')
    (g' : (hom j l).Hom y' y'') (f'' : (hom i j).Hom x'' x''') (g'' : (hom j l).Hom y'' y''') :
    (hom i l).total ((hom i l).right (comp f g f' g').hom (box f'' g'') ≫
        (comp ((hom i j).mul f f') ((hom j l).mul g g') f'' g'').hom) =
      (hom i l).total ((hom i l).left (box f g) (comp f' g' f'' g'').hom ≫
        (comp f g ((hom i j).mul f' f'') ((hom j l).mul g' g'')).hom)
  /-- The comparison is trivial when the second factor on the left is an identity. -/
  comp_one_left {i j l : ι} {x x' : (hom i j).Obj} {y y' y'' : (hom j l).Obj}
    (f : (hom i j).Hom x x') (g : (hom j l).Hom y y') (g' : (hom j l).Hom y' y'') :
    (hom i l).total (comp f g ((hom i j).one x') g').hom =
      (hom i l).total (𝟙 (box f ((hom j l).mul g g')))
  /-- The comparison is trivial when the first factor on the right is an identity. -/
  comp_one_right {i j l : ι} {x x' x'' : (hom i j).Obj} {y y' : (hom j l).Obj}
    (f : (hom i j).Hom x x') (f' : (hom i j).Hom x' x'') (g' : (hom j l).Hom y y') :
    (hom i l).total (comp f ((hom j l).one y) f' g').hom =
      (hom i l).total (𝟙 (box ((hom i j).mul f f') g'))
  /-- The unit is a left unit for products. -/
  unit_map {i j : ι} {x x' : (hom i j).Obj} {f f' : (hom i j).Hom x x'} (α : f ⟶ f') :
    (hom i j).total (map (𝟙 ((hom i i).one (unit i))) α) = (hom i j).total α
  /-- The unit is a right unit for products. -/
  map_unit {i j : ι} {x x' : (hom i j).Obj} {f f' : (hom i j).Hom x x'} (α : f ⟶ f') :
    (hom i j).total (map α (𝟙 ((hom j j).one (unit j)))) = (hom i j).total α
  /-- Products are associative. -/
  map_assoc {i j l m : ι} {x x' : (hom i j).Obj} {y y' : (hom j l).Obj} {z z' : (hom l m).Obj}
    {f f' : (hom i j).Hom x x'} {g g' : (hom j l).Hom y y'} {h h' : (hom l m).Hom z z'}
    (α : f ⟶ f') (β : g ⟶ g') (γ : h ⟶ h') :
    (hom i m).total (map (map α β) γ) = (hom i m).total (map α (map β γ))
  /-- The comparison is compatible with products of three factors. -/
  comp_tensor {i j l m : ι} {x x' x'' : (hom i j).Obj} {y y' y'' : (hom j l).Obj}
    {z z' z'' : (hom l m).Obj} (f : (hom i j).Hom x x') (g : (hom j l).Hom y y')
    (h : (hom l m).Hom z z') (f' : (hom i j).Hom x' x'') (g' : (hom j l).Hom y' y'')
    (h' : (hom l m).Hom z' z'') :
    (hom i m).total ((comp (box f g) h (box f' g') h').hom ≫
        map (comp f g f' g').hom (𝟙 ((hom l m).mul h h'))) =
      (hom i m).total ((comp f (box g h) f' (box g' h')).hom ≫
        map (𝟙 ((hom i j).mul f f')) (comp g h g' h').hom)

namespace TwoCatCore

variable {k : Type w} [Field k] {B : TwoCatCore.{w, u} k}

/-- Equal 2-morphisms have equal cells. -/
theorem cell_of_total {x y x' y' : B.toTwoCat} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (h : B.total θ = B.total θ') : cell θ = cell θ' :=
  congrArg (fun t : B.Total => (cell (B := B.toTwoCat) t.hom)) h

end TwoCatCore

section

variable {B : Type u} [Bicategory.{u, u} B] {x y z : B}

/-- The cell of a whiskering on the left followed by a 2-morphism. -/
theorem arr_horiz_vert (f : x ⟶ y) {g g' : y ⟶ z} (κ : g ⟶ g') {h : x ⟶ z} (ρ : f ≫ g' ⟶ h) :
    (arr f * cell κ) ++ cell ρ = cell (f ◁ κ ≫ ρ) := by
  rw [← cell_whiskerLeft, cell_comp]

/-- The cell of a whiskering on the right followed by a 2-morphism. -/
theorem horiz_arr_vert {f f' : x ⟶ y} (θ : f ⟶ f') (g : y ⟶ z) {h : x ⟶ z} (ρ : f' ≫ g ⟶ h) :
    (cell θ * arr g) ++ cell ρ = cell (θ ▷ g ≫ ρ) := by
  rw [← cell_whiskerRight, cell_comp]

end

namespace GrayCore

variable {k : Type w} [Field k] {ι : Type} (D : GrayCore.{w, u} k ι)

/-- The products of the linear Gray category. -/
def toGrayBox : GrayBox.{w, u} k ι where
  hom i j := (D.hom i j).toTwoCat
  unit := D.unit
  tensor := D.tensor
  box := D.box
  map := D.map
  map_id := D.map_id
  map_comp := D.map_comp
  map_add_left := D.map_add_left
  map_add_right := D.map_add_right
  map_smul_left := D.map_smul_left
  map_smul_right := D.map_smul_right
  box_id := D.box_one
  comp := D.comp
  comp_natural := D.comp_natural
  comp_assoc f g f' g' f'' g'' := (horiz_arr_vert _ _ _).trans
    ((TwoCatCore.cell_of_total (D.comp_assoc f g f' g' f'' g'')).trans (arr_horiz_vert _ _ _).symm)
  comp_id_left f g g' := TwoCatCore.cell_of_total (D.comp_one_left f g g')
  comp_id_right f f' g' := TwoCatCore.cell_of_total (D.comp_one_right f f' g')
  unit_map α := TwoCatCore.cell_of_total (D.unit_map α)
  map_unit α := TwoCatCore.cell_of_total (D.map_unit α)
  map_assoc α β γ := TwoCatCore.cell_of_total (D.map_assoc α β γ)
  comp_tensor f g h f' g' h' := (cell_comp _ _).symm.trans
    ((TwoCatCore.cell_of_total (D.comp_tensor f g h f' g' h')).trans (cell_comp _ _))

end GrayCore

end FurtherProofs.GrayCategories
