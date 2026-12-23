/-
Pseudofunctors between strict bicategories that preserve identities.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells
import Mathlib.Data.Set.Image

/-!
# Pseudofunctors in cells

The product of a linear Gray category is a pseudofunctor of two variables that preserves identities
strictly.  Here such pseudofunctors are described by equations of cells, without casts.

* `FurtherProofs.GrayCategories.UnitalFun X E`: pseudofunctors that preserve identities.
* `FurtherProofs.GrayCategories.UnitalFun.on`: the images of sets of cells.
* `FurtherProofs.GrayCategories.UnitalFun.conj`: 2-morphisms between composites, carried to the
  composites of the images.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories

/-- A pseudofunctor between strict bicategories that preserves identities strictly. -/
structure UnitalFun (X : Type u) [Bicategory.{w, v} X] (E : Type u₁) [Bicategory.{w₁, v₁} E] where
  /-- The images of objects. -/
  obj : X → E
  /-- The images of 1-morphisms. -/
  fn {x y : X} (f : x ⟶ y) : obj x ⟶ obj y
  /-- The images of 2-morphisms. -/
  map {x y : X} {f g : x ⟶ y} (α : f ⟶ g) : fn f ⟶ fn g
  /-- Identities are preserved. -/
  map_id {x y : X} (f : x ⟶ y) : map (𝟙 f) = 𝟙 (fn f)
  /-- Composites of 2-morphisms are preserved. -/
  map_comp {x y : X} {f g h : x ⟶ y} (α : f ⟶ g) (β : g ⟶ h) : map (α ≫ β) = map α ≫ map β
  /-- Identities of objects are preserved. -/
  fn_id (x : X) : fn (𝟙 x) = 𝟙 (obj x)
  /-- The comparison of composites. -/
  comp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : fn f ≫ fn g ≅ fn (f ≫ g)
  /-- It is natural. -/
  comp_natural {x y z : X} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g') :
    (map α ▷ fn g ≫ fn f' ◁ map β) ≫ (comp f' g').hom = (comp f g).hom ≫ map (α ▷ g ≫ f' ◁ β)
  /-- It is associative. -/
  comp_assoc {x y z t : X} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    (cell (comp f g).hom * arr (fn h)) ++ cell (comp (f ≫ g) h).hom =
      (arr (fn f) * cell (comp g h).hom) ++ cell (comp f (g ≫ h)).hom
  /-- It is trivial when the first factor is an identity. -/
  comp_id_left {x y : X} (f : x ⟶ y) : cell (comp (𝟙 x) f).hom = arr (fn f)
  /-- It is trivial when the second factor is an identity. -/
  comp_id_right {x y : X} (f : x ⟶ y) : cell (comp f (𝟙 y)).hom = arr (fn f)

namespace UnitalFun

variable {X : Type u} [Bicategory.{w, v} X] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  (F : UnitalFun X E) {x y z t : X}

/-- The images of sets of cells. -/
def on (S : Cells X) : Cells E :=
  (fun c => ⟨F.obj c.src, F.obj c.tgt, F.fn c.dom, F.fn c.cod, F.map c.hom⟩) '' S

/-- The image of the cell of a 2-morphism. -/
theorem on_cell {f g : x ⟶ y} (α : f ⟶ g) : F.on (cell α) = cell (F.map α) :=
  Set.image_singleton

/-- The image of the cell of a 1-morphism. -/
theorem on_arr (f : x ⟶ y) : F.on (arr f) = arr (F.fn f) := by
  rw [on_cell, F.map_id]

/-- The image of a vertical product. -/
theorem on_vert {f g g' h : x ⟶ y} (α : f ⟶ g) (e : g = g') (β : g' ⟶ h) :
    F.on (cell α ++ cell β) = F.on (cell α) ++ F.on (cell β) := by
  subst e
  rw [← cell_comp, on_cell, on_cell, on_cell, F.map_comp, cell_comp]

/-- The image of a vertical product of three 2-morphisms. -/
theorem on_vert_triple {f g g' h h' l : x ⟶ y} (α : f ⟶ g) (e : g = g') (β : g' ⟶ h) (e' : h = h')
    (γ : h' ⟶ l) : F.on (cell α ++ (cell β ++ cell γ)) =
      F.on (cell α) ++ (F.on (cell β) ++ F.on (cell γ)) := by
  subst e e'
  rw [← F.on_vert β rfl, ← cell_comp, F.on_vert α rfl]

/-- The comparison is natural. -/
theorem on_horiz {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g') :
    (F.on (cell α) * F.on (cell β)) ++ cell (F.comp f' g').hom =
      cell (F.comp f g).hom ++ F.on (cell α * cell β) := by
  rw [on_cell, on_cell, cell_horiz, cell_horiz, ← cell_comp, F.comp_natural, on_cell, cell_comp]

/-- The inverse comparison is natural. -/
theorem inv_on_horiz {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g') :
    cell (F.comp f g).inv ++ (F.on (cell α) * F.on (cell β)) =
      F.on (cell α * cell β) ++ cell (F.comp f' g').inv := by
  rw [on_cell, on_cell, cell_horiz, cell_horiz, on_cell, ← cell_comp, ← cell_comp]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact F.comp_natural α β

/-- The comparison is natural in the first factor. -/
theorem on_horiz_arr {f f' : x ⟶ y} (α : f ⟶ f') (g : y ⟶ z) :
    (F.on (cell α) * arr (F.fn g)) ++ cell (F.comp f' g).hom =
      cell (F.comp f g).hom ++ F.on (cell α * arr g) := by
  rw [← F.on_arr, F.on_horiz]

/-- The comparison is natural in the second factor. -/
theorem arr_on_horiz (f : x ⟶ y) {g g' : y ⟶ z} (β : g ⟶ g') :
    (arr (F.fn f) * F.on (cell β)) ++ cell (F.comp f g').hom =
      cell (F.comp f g).hom ++ F.on (arr f * cell β) := by
  rw [← F.on_arr, F.on_horiz]

/-- The inverse comparison is natural in the first factor. -/
theorem inv_on_horiz_arr {f f' : x ⟶ y} (α : f ⟶ f') (g : y ⟶ z) :
    cell (F.comp f g).inv ++ (F.on (cell α) * arr (F.fn g)) =
      F.on (cell α * arr g) ++ cell (F.comp f' g).inv := by
  rw [← F.on_arr, F.inv_on_horiz]

/-- The inverse comparison is natural in the second factor. -/
theorem inv_arr_on_horiz (f : x ⟶ y) {g g' : y ⟶ z} (β : g ⟶ g') :
    cell (F.comp f g).inv ++ (arr (F.fn f) * F.on (cell β)) =
      F.on (arr f * cell β) ++ cell (F.comp f g').inv := by
  rw [← F.on_arr, F.inv_on_horiz]

/-- The comparison depends on the 1-morphisms only. -/
theorem comp_congr {f f' : x ⟶ y} {g g' : y ⟶ z} (hf : f = f') (hg : g = g') :
    cell (F.comp f g).hom = cell (F.comp f' g').hom := by
  rw [hf, hg]

/-- The inverse comparison depends on the 1-morphisms only. -/
theorem inv_congr {f f' : x ⟶ y} {g g' : y ⟶ z} (hf : f = f') (hg : g = g') :
    cell (F.comp f g).inv = cell (F.comp f' g').inv := by
  rw [hf, hg]

/-- The comparison is associative, with one inverse on the left. -/
theorem inv_comp_assoc (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    (arr (F.fn f) * cell (F.comp g h).inv) ++ (cell (F.comp f g).hom * arr (F.fn h)) =
      cell (F.comp f (g ≫ h)).hom ++ cell (F.comp (f ≫ g) h).inv := by
  have e := congrArg (fun S => (arr (F.fn f) * cell (F.comp g h).inv) ++
    (S ++ cell (F.comp (f ≫ g) h).inv)) (F.comp_assoc f g h)
  simp only [vert_assoc] at e
  rw [← cell_comp, Iso.hom_inv_id, ← cell_whiskerRight, vert_arr, ← vert_assoc _ (_ * _) (_ ++ _),
    ← arr_horiz_vert_of _ _ rfl, ← cell_comp, Iso.inv_hom_id, ← arr_comp, ← vert_assoc,
    arr_vert] at e
  rwa [cell_whiskerRight] at e

/-- The comparison is associative, with one inverse on the right. -/
theorem comp_inv_assoc (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    (cell (F.comp f g).inv * arr (F.fn h)) ++ (arr (F.fn f) * cell (F.comp g h).hom) =
      cell (F.comp (f ≫ g) h).hom ++ cell (F.comp f (g ≫ h)).inv := by
  have e := congrArg (fun S => (cell (F.comp f g).inv * arr (F.fn h)) ++
    (S ++ cell (F.comp f (g ≫ h)).inv)) (F.comp_assoc f g h).symm
  simp only [vert_assoc] at e
  rw [← cell_comp, Iso.hom_inv_id, ← cell_whiskerLeft, vert_arr, ← vert_assoc _ (_ * _) (_ ++ _),
    ← vert_horiz_arr_of _ rfl, ← cell_comp, Iso.inv_hom_id, ← arr_comp, ← vert_assoc,
    arr_vert] at e
  rwa [cell_whiskerLeft] at e

/-- A 2-morphism between composites, carried to the composites of the images. -/
def conj {y' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {c c' : x ⟶ z}
    (hc : c = f ≫ g) (hc' : c' = f' ≫ g') (θ : c ⟶ c') : F.fn f ≫ F.fn g ⟶ F.fn f' ≫ F.fn g' :=
  (F.comp f g).hom ≫ eqToHom (by rw [hc]) ≫ F.map θ ≫ eqToHom (by rw [hc']) ≫ (F.comp f' g').inv

/-- The cell of a 2-morphism that is carried to the images. -/
theorem cell_conj {y' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {c c' : x ⟶ z}
    (hc : c = f ≫ g) (hc' : c' = f' ≫ g') (θ : c ⟶ c') : cell (F.conj hc hc' θ) =
      cell (F.comp f g).hom ++ (F.on (cell θ) ++ cell (F.comp f' g').inv) := by
  rw [conj, cell_comp_casts, F.on_cell]

/-- The identity is carried to the identity. -/
theorem conj_id {f : x ⟶ y} {g : y ⟶ z} {c : x ⟶ z} (hc : c = f ≫ g) :
    F.conj hc hc (𝟙 c) = 𝟙 (F.fn f ≫ F.fn g) := by
  simp [conj, F.map_id]

/-- Composites are carried to composites. -/
theorem conj_comp {y' y'' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {f'' : x ⟶ y''}
    {g'' : y'' ⟶ z} {c c' c'' : x ⟶ z} (hc : c = f ≫ g) (hc' : c' = f' ≫ g')
    (hc'' : c'' = f'' ≫ g'') (θ : c ⟶ c') (κ : c' ⟶ c'') :
    F.conj hc hc'' (θ ≫ κ) = F.conj hc hc' θ ≫ F.conj hc' hc'' κ := by
  simp [conj, F.map_comp]

/-- An isomorphism between composites, carried to the composites of the images. -/
def conjIso {y' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {c c' : x ⟶ z}
    (hc : c = f ≫ g) (hc' : c' = f' ≫ g') (e : c ≅ c') :
    F.fn f ≫ F.fn g ≅ F.fn f' ≫ F.fn g' where
  hom := F.conj hc hc' e.hom
  inv := F.conj hc' hc e.inv
  hom_inv_id := by rw [← F.conj_comp, e.hom_inv_id, F.conj_id]
  inv_hom_id := by rw [← F.conj_comp, e.inv_hom_id, F.conj_id]

/-- The comparison of composites of three 1-morphisms. -/
def triple (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) : Cells E :=
  (arr (F.fn f) * cell (F.comp g h).hom) ++ cell (F.comp f (g ≫ h)).hom

/-- A 2-morphism that is carried to the images, followed by the comparison. -/
theorem conj_comp_hom {y' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {c c' : x ⟶ z}
    (hc : c = f ≫ g) (hc' : c' = f' ≫ g') (θ : c ⟶ c') :
    cell (F.conj hc hc' θ) ++ cell (F.comp f' g').hom =
      cell (F.comp f g).hom ++ F.on (cell θ) := by
  have h : cell ((F.comp f' g').inv ≫ (F.comp f' g').hom) = arr (F.fn c') := by
    rw [Iso.inv_hom_id, hc']
  rw [F.cell_conj, vert_assoc, vert_assoc, ← cell_comp (F.comp f' g').inv, h, F.on_cell, vert_arr]

/-- Comparison of three 1-morphisms behind a 2-morphism of the last two. -/
theorem arr_conj_triple {z' : X} (f : x ⟶ y) {g : y ⟶ z} {h : z ⟶ t} {g' : y ⟶ z'} {h' : z' ⟶ t}
    {c c' : y ⟶ t} (hc : c = g ≫ h) (hc' : c' = g' ≫ h') (θ : c ⟶ c') :
    (arr (F.fn f) * cell (F.conj hc hc' θ)) ++ F.triple f g' h' =
      F.triple f g h ++ F.on (arr f * cell θ) := by
  rw [triple, triple, ← vert_assoc, ← arr_horiz_vert_of _ _ rfl, F.conj_comp_hom, F.on_cell,
    arr_horiz_vert_of _ _ (congrArg F.fn hc.symm), vert_assoc, vert_assoc, ← F.on_cell,
    F.comp_congr rfl hc'.symm, F.comp_congr rfl hc.symm, F.arr_on_horiz]

/-- Comparison of three 1-morphisms behind a 2-morphism of the first two. -/
theorem conj_arr_triple {y' : X} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} (h : z ⟶ t)
    {c c' : x ⟶ z} (hc : c = f ≫ g) (hc' : c' = f' ≫ g') (θ : c ⟶ c') :
    (cell (F.conj hc hc' θ) * arr (F.fn h)) ++ F.triple f' g' h =
      F.triple f g h ++ F.on (cell θ * arr h) := by
  rw [triple, triple, ← F.comp_assoc, ← F.comp_assoc, ← vert_assoc, ← vert_horiz_arr_of _ rfl,
    F.conj_comp_hom, F.on_cell, vert_horiz_arr_of _ (congrArg F.fn hc.symm), vert_assoc, vert_assoc,
    ← F.on_cell, F.comp_congr hc'.symm rfl, F.comp_congr hc.symm rfl, F.on_horiz_arr]

end UnitalFun

end FurtherProofs.GrayCategories
