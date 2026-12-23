/-
Products of 2-morphisms between composites in a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Pseudofunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Products
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The product of a linear Gray category as a pseudofunctor

* `FurtherProofs.GrayCategories.GrayBox.product`: the product as a pseudofunctor.
* `FurtherProofs.GrayCategories.GrayBox.gather`,
  `FurtherProofs.GrayCategories.GrayBox.carry`: products of 2-morphisms from and between
  composites, with their associativity.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} {i j l m : ι}

namespace GrayBox

variable (D : GrayBox.{w, u} k ι)

/-- The product of a linear Gray category, as a pseudofunctor. -/
abbrev product (i j l : ι) : UnitalFun (D.hom i j × D.hom j l) (D.hom i l) where
  obj x := D.tensor x.1 x.2
  fn f := D.box f.1 f.2
  map α := D.map α.1 α.2
  map_id f := D.map_id f.1 f.2
  map_comp α β := D.map_comp α.1 β.1 α.2 β.2
  fn_id x := D.box_id x.1 x.2
  comp f g := D.comp f.1 f.2 g.1 g.2
  comp_natural α β := D.comp_natural α.1 α.2 β.1 β.2
  comp_assoc f g h := D.comp_assoc f.1 f.2 g.1 g.2 h.1 h.2
  comp_id_left f := (D.comp_id_right _ _ _).trans
    (congrArg (fun p => arr (D.box p f.2)) (Strict.id_comp f.1))
  comp_id_right f := (D.comp_id_left _ _ _).trans
    (congrArg (fun p => arr (D.box f.1 p)) (Strict.comp_id f.2))

/-- Products of 2-morphisms between composites, carried to composites of products. -/
def carry {x x' a a' : D.hom i j} {y y' b b' : D.hom j l} {f : x ⟶ a} {f' : a ⟶ x'}
    {g : x ⟶ a'} {g' : a' ⟶ x'} {p q : x ⟶ x'} {f₁ : y ⟶ b} {f₁' : b ⟶ y'} {g₁ : y ⟶ b'}
    {g₁' : b' ⟶ y'} {p₁ q₁ : y ⟶ y'} (hp : p = f ≫ f') (hq : q = g ≫ g') (α : p ⟶ q)
    (hp₁ : p₁ = f₁ ≫ f₁') (hq₁ : q₁ = g₁ ≫ g₁') (β : p₁ ⟶ q₁) :
    D.box f f₁ ≫ D.box f' f₁' ⟶ D.box g g₁ ≫ D.box g' g₁' :=
  (D.comp f f₁ f' f₁').hom ≫ eqToHom (by rw [hp, hp₁]) ≫ D.map α β ≫ eqToHom (by rw [hq, hq₁]) ≫
    (D.comp g g₁ g' g₁').inv

section

variable {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {z z' z'' : D.hom l m}

/-- The comparison for products of three factors. -/
def tripleLeft (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'')
    (h' : z' ⟶ z'') : D.box (D.box f g) h ≫ D.box (D.box f' g') h' ≅
      D.box (D.box (f ≫ f') (g ≫ g')) (h ≫ h') :=
  D.comp (D.box f g) h (D.box f' g') h' ≪≫ D.mapIso (D.comp f g f' g') (Iso.refl _)

/-- The comparison for products of three factors, with the last two taken together. -/
def tripleRight (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'')
    (h' : z' ⟶ z'') : D.box f (D.box g h) ≫ D.box f' (D.box g' h') ≅
      D.box (f ≫ f') (D.box (g ≫ g') (h ≫ h')) :=
  D.comp f (D.box g h) f' (D.box g' h') ≪≫ D.mapIso (Iso.refl _) (D.comp g h g' h')

/-- The two comparisons agree. -/
theorem cell_tripleLeft (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'')
    (h' : z' ⟶ z'') :
    cell (D.tripleLeft f g h f' g' h').hom = cell (D.tripleRight f g h f' g' h').hom :=
  (cell_comp _ _).trans ((D.comp_tensor f g h f' g' h').trans (cell_comp _ _).symm)

end

/-- Products of 2-morphisms from composites, from a composite of products. -/
def gather {x x' a : D.hom i j} {y y' b : D.hom j l} {f : x ⟶ a} {f' : a ⟶ x'} {p q : x ⟶ x'}
    {f₁ : y ⟶ b} {f₁' : b ⟶ y'} {p₁ q₁ : y ⟶ y'} (hp : p = f ≫ f') (α : p ⟶ q)
    (hp₁ : p₁ = f₁ ≫ f₁') (β : p₁ ⟶ q₁) : D.box f f₁ ≫ D.box f' f₁' ⟶ D.box q q₁ :=
  (D.comp f f₁ f' f₁').hom ≫ eqToHom (by rw [hp, hp₁]) ≫ D.map α β

/-- Products from composites of products are associative. -/
theorem gather_assoc {x x' a : D.hom i j} {y y' b : D.hom j l} {z z' c : D.hom l m} {f : x ⟶ a}
    {f' : a ⟶ x'} {p q : x ⟶ x'} {f₁ : y ⟶ b} {f₁' : b ⟶ y'} {p₁ q₁ : y ⟶ y'} {f₂ : z ⟶ c}
    {f₂' : c ⟶ z'} {p₂ q₂ : z ⟶ z'} (hp : p = f ≫ f') (α : p ⟶ q) (hp₁ : p₁ = f₁ ≫ f₁')
    (β : p₁ ⟶ q₁) (hp₂ : p₂ = f₂ ≫ f₂') (γ : p₂ ⟶ q₂) :
    cell (D.gather rfl (D.gather hp α hp₁ β) hp₂ γ) =
      cell (D.gather hp α rfl (D.gather hp₁ β hp₂ γ)) := by
  subst hp hp₁ hp₂
  have h₁ : D.gather rfl (D.gather rfl α rfl β) rfl γ =
      (D.tripleLeft f f₁ f₂ f' f₁' f₂').hom ≫ D.map (D.map α β) γ := by
    simp [gather, tripleLeft, ← D.map_comp]
  have h₂ : D.gather rfl α rfl (D.gather rfl β rfl γ) =
      (D.tripleRight f f₁ f₂ f' f₁' f₂').hom ≫ D.map α (D.map β γ) := by
    simp [gather, tripleRight, ← D.map_comp]
  rw [h₁, h₂, cell_comp, cell_comp, D.cell_tripleLeft, D.map_assoc]

section

variable {x x' a a' : D.hom i j} {y y' b b' : D.hom j l} {z z' c c' : D.hom l m}
  {f : x ⟶ a} {f' : a ⟶ x'} {g : x ⟶ a'} {g' : a' ⟶ x'} {p q : x ⟶ x'}
  {f₁ : y ⟶ b} {f₁' : b ⟶ y'} {g₁ : y ⟶ b'} {g₁' : b' ⟶ y'} {p₁ q₁ : y ⟶ y'}
  {f₂ : z ⟶ c} {f₂' : c ⟶ z'} {g₂ : z ⟶ c'} {g₂' : c' ⟶ z'} {p₂ q₂ : z ⟶ z'}
  (hp : p = f ≫ f') (hq : q = g ≫ g') (α : p ⟶ q) (hp₁ : p₁ = f₁ ≫ f₁') (hq₁ : q₁ = g₁ ≫ g₁')
  (β : p₁ ⟶ q₁) (hp₂ : p₂ = f₂ ≫ f₂') (hq₂ : q₂ = g₂ ≫ g₂') (γ : p₂ ⟶ q₂)

/-- Products of three factors, carried to composites of products. -/
theorem carry_tripleLeft :
    D.carry rfl rfl (D.carry hp hq α hp₁ hq₁ β) hp₂ hq₂ γ ≫ (D.tripleLeft g g₁ g₂ g' g₁' g₂').hom =
      (D.tripleLeft f f₁ f₂ f' f₁' f₂').hom ≫ eqToHom (by rw [hp, hp₁, hp₂]) ≫
        D.map (D.map α β) γ ≫ eqToHom (by rw [hq, hq₁, hq₂]) := by
  subst hp hq hp₁ hq₁ hp₂ hq₂
  simp [carry, tripleLeft, ← D.map_comp]

/-- Products of three factors, carried to composites of products. -/
theorem carry_tripleRight :
    D.carry hp hq α rfl rfl (D.carry hp₁ hq₁ β hp₂ hq₂ γ) ≫
        (D.tripleRight g g₁ g₂ g' g₁' g₂').hom =
      (D.tripleRight f f₁ f₂ f' f₁' f₂').hom ≫ eqToHom (by rw [hp, hp₁, hp₂]) ≫
        D.map α (D.map β γ) ≫ eqToHom (by rw [hq, hq₁, hq₂]) := by
  subst hp hq hp₁ hq₁ hp₂ hq₂
  simp [carry, tripleRight, ← D.map_comp]

/-- Products that are carried to composites of products are associative. -/
theorem carry_assoc : cell (D.carry rfl rfl (D.carry hp hq α hp₁ hq₁ β) hp₂ hq₂ γ) =
    cell (D.carry hp hq α rfl rfl (D.carry hp₁ hq₁ β hp₂ hq₂ γ)) := by
  refine vert_cancel (D.cell_tripleLeft g g₁ g₂ g' g₁' g₂') ?_
  rw [← cell_comp, ← cell_comp, carry_tripleLeft, carry_tripleRight, cell_comp_eqToHom_comp,
    cell_comp_eqToHom_comp, cell_comp_eqToHom, cell_comp_eqToHom, D.cell_tripleLeft, D.map_assoc]

end

/-- Products of 1-morphisms are associative. -/
theorem arr_box_assoc {x x' : D.hom i j} {y y' : D.hom j l} {z z' : D.hom l m} (f : x ⟶ x')
    (g : y ⟶ y') (h : z ⟶ z') : arr (D.box (D.box f g) h) = arr (D.box f (D.box g h)) := by
  rw [arr_box, arr_box, ← D.map_id, ← D.map_id, D.map_assoc]

/-- The unit is a left unit for products of 1-morphisms. -/
theorem arr_unit_box {x x' : D.hom i j} (f : x ⟶ x') :
    arr (D.box (𝟙 (D.unit i)) f) = arr f := by
  rw [arr_box, D.unit_map]

/-- The unit is a right unit for products of 1-morphisms. -/
theorem arr_box_unit {x x' : D.hom i j} (f : x ⟶ x') :
    arr (D.box f (𝟙 (D.unit j))) = arr f := by
  rw [arr_box, D.map_unit]

/-- The unit is a left unit for products from composites. -/
theorem unit_gather {x a x' : D.hom i j} {f : x ⟶ a} {f' : a ⟶ x'} {p q : x ⟶ x'} (hp : p = f ≫ f')
    (α : p ⟶ q) : cell (D.gather (Strict.id_comp _).symm (𝟙 (𝟙 (D.unit i))) hp α) = cell α := by
  rw [gather, cell_comp_eqToHom_comp, D.comp_id_left, arr_vert_of (by rw [hp]), D.unit_map]

/-- The unit is a right unit for products from composites. -/
theorem gather_unit {x a x' : D.hom i j} {f : x ⟶ a} {f' : a ⟶ x'} {p q : x ⟶ x'} (hp : p = f ≫ f')
    (α : p ⟶ q) : cell (D.gather hp α (Strict.id_comp _).symm (𝟙 (𝟙 (D.unit j)))) = cell α := by
  rw [gather, cell_comp_eqToHom_comp, D.comp_id_right, arr_vert_of (by rw [hp]), D.map_unit]

/-- The unit is a left unit for products of 2-morphisms between composites. -/
theorem unit_carry {x a a' x' : D.hom i j} {f : x ⟶ a} {f' : a ⟶ x'} {g : x ⟶ a'} {g' : a' ⟶ x'}
    {p q : x ⟶ x'} (hp : p = f ≫ f') (hq : q = g ≫ g') (α : p ⟶ q) :
    cell (D.carry (Strict.id_comp _).symm (Strict.id_comp _).symm (𝟙 (𝟙 (D.unit i))) hp hq α) =
      cell α := by
  have h := cell_inv (e' := Iso.refl _) (D.comp_id_left (𝟙 (D.unit i)) g g')
  rw [carry, cell_comp_casts, D.comp_id_left, h, ← vert_assoc, arr_vert_of (by rw [hp]),
    Iso.refl_inv, vert_arr_of (by rw [hq]), D.unit_map]

/-- The unit is a right unit for products of 2-morphisms between composites. -/
theorem carry_unit {x a a' x' : D.hom i j} {f : x ⟶ a} {f' : a ⟶ x'} {g : x ⟶ a'} {g' : a' ⟶ x'}
    {p q : x ⟶ x'} (hp : p = f ≫ f') (hq : q = g ≫ g') (α : p ⟶ q) :
    cell (D.carry hp hq α (Strict.id_comp _).symm (Strict.id_comp _).symm (𝟙 (𝟙 (D.unit j)))) =
      cell α := by
  have h := cell_inv (e' := Iso.refl _) (D.comp_id_right g g' (𝟙 (D.unit j)))
  rw [carry, cell_comp_casts, D.comp_id_right, h, ← vert_assoc, arr_vert_of (by rw [hp]),
    Iso.refl_inv, vert_arr_of (by rw [hq]), D.map_unit]

end GrayBox

end FurtherProofs.GrayCategories
