/-
Cells of a strict bicategory: 2-morphisms with their ends, without casts.
-/
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Data.Set.Insert

/-!
# Cells of a strict bicategory

In a strict bicategory many composites of 2-morphisms have the same ends only up to an equality of
1-morphisms or of objects.  Here a 2-morphism is taken together with its ends, as an element of a
set of *cells*, so that such casts disappear: `cell θ = cell θ'` says that `θ` and `θ'` are equal up
to equalities of their ends.  Sets of cells have a vertical product `S ++ T` and a horizontal
product `S * T`, both associative, and computations with 2-morphisms are done with these products.

* `FurtherProofs.GrayCategories.Cells B`: sets of 2-morphisms with their ends.
* `FurtherProofs.GrayCategories.cell`: the set of one 2-morphism.
* `FurtherProofs.GrayCategories.arr`: the cell of a 1-morphism.
* `FurtherProofs.GrayCategories.cell_eq_iff`: equality of cells and heterogeneous equality.
-/

universe v u v₁ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories

variable (B : Type u) [Bicategory.{v₁, v} B]

/-- A 2-morphism with its ends. -/
structure TotalCell where
  /-- The first object. -/
  src : B
  /-- The second object. -/
  tgt : B
  /-- The source. -/
  dom : src ⟶ tgt
  /-- The target. -/
  cod : src ⟶ tgt
  /-- The 2-morphism. -/
  hom : dom ⟶ cod

/-- Sets of 2-morphisms with their ends. -/
abbrev Cells := Set (TotalCell B)

variable {B}

/-- The set of one 2-morphism. -/
def cell {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) : Cells B := {⟨x, y, f, g, θ⟩}

/-- The cell of a 1-morphism, which is that of its identity. -/
abbrev arr {x y : B} (f : x ⟶ y) : Cells B := cell (𝟙 f)

/-- The cell of an identity. -/
theorem cell_id {x y : B} (f : x ⟶ y) : cell (𝟙 f) = arr f := rfl

/-- Two 2-morphisms have the same cell when their ends and they themselves are equal. -/
theorem cell_eq_iff {x y x' y' : B} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} : cell θ = cell θ' ↔ x = x' ∧ y = y' ∧ f ≍ f' ∧ g ≍ g' ∧ θ ≍ θ' := by
  refine ⟨fun h => by simpa using Set.singleton_injective h, ?_⟩
  rintro ⟨rfl, rfl, h₁, h₂, h₃⟩
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rw [eq_of_heq h₃]

/-- Two 2-morphisms with the same ends are equal if they are equal as cells. -/
theorem cell_injective {x y : B} {f g : x ⟶ y} {θ θ' : f ⟶ g} (h : cell θ = cell θ') :
    θ = θ' :=
  eq_of_heq (cell_eq_iff.1 h).2.2.2.2

/-- Equal cells have the same source. -/
theorem dom_eq {x y : B} {f g f' g' : x ⟶ y} {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (h : cell θ = cell θ') : f = f' :=
  eq_of_heq (cell_eq_iff.1 h).2.2.1

/-- Isomorphisms with equal cells have inverses with equal cells. -/
theorem cell_inv {x y x' y' : B} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {e : f ≅ g} {e' : f' ≅ g'}
    (h : cell e.hom = cell e'.hom) : cell e.inv = cell e'.inv := by
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := Iso.ext (eq_of_heq h₃)
  rfl

/-- The vertical composites of two sets of cells. -/
inductive VertComp (S T : Cells B) : TotalCell B → Prop
  | mk {x y : B} {f g h : x ⟶ y} (θ : f ⟶ g) (κ : g ⟶ h) (hθ : ⟨x, y, f, g, θ⟩ ∈ S)
    (hκ : ⟨x, y, g, h, κ⟩ ∈ T) : VertComp S T ⟨x, y, f, h, θ ≫ κ⟩

/-- The horizontal composites of two sets of cells. -/
inductive HorizComp (S T : Cells B) : TotalCell B → Prop
  | mk {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g')
    (hθ : ⟨x, y, f, f', θ⟩ ∈ S) (hκ : ⟨y, z, g, g', κ⟩ ∈ T) :
    HorizComp S T ⟨x, z, f ≫ g, f' ≫ g', θ ▷ g ≫ f' ◁ κ⟩

/-- The vertical product of two sets of cells. -/
instance : Append (Cells B) := ⟨fun S T => {c | VertComp S T c}⟩

/-- The horizontal product of two sets of cells. -/
instance : Mul (Cells B) := ⟨fun S T => {c | HorizComp S T c}⟩

/-- The vertical product is associative. -/
theorem vert_assoc (S T U : Cells B) : (S ++ T) ++ U = S ++ (T ++ U) := by
  ext c
  constructor
  · rintro ⟨_, ρ, ⟨θ, κ, hθ, hκ⟩, hρ⟩
    rw [Category.assoc]
    exact ⟨θ, κ ≫ ρ, hθ, ⟨κ, ρ, hκ, hρ⟩⟩
  · rintro ⟨θ, _, hθ, ⟨κ, ρ, hκ, hρ⟩⟩
    rw [← Category.assoc]
    exact ⟨θ ≫ κ, ρ, ⟨θ, κ, hθ, hκ⟩, hρ⟩

/-- The cell of a composite. -/
theorem cell_comp {x y : B} {f g h : x ⟶ y} (θ : f ⟶ g) (κ : g ⟶ h) :
    cell (θ ≫ κ) = cell θ ++ cell κ := by
  ext c
  constructor
  · rintro rfl
    exact ⟨θ, κ, rfl, rfl⟩
  · rintro ⟨θ', κ', hθ, hκ⟩
    cases hθ
    cases hκ
    rfl

/-- The cell of a horizontal composite. -/
theorem cell_horiz {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g') :
    cell θ * cell κ = cell (θ ▷ g ≫ f' ◁ κ) := by
  ext c
  constructor
  · rintro ⟨θ', κ', hθ, hκ⟩
    cases hθ
    cases hκ
    rfl
  · rintro rfl
    exact ⟨θ, κ, rfl, rfl⟩

/-- The cell of a whiskering on the left. -/
theorem cell_whiskerLeft {x y z : B} (f : x ⟶ y) {g g' : y ⟶ z} (κ : g ⟶ g') :
    cell (f ◁ κ) = arr f * cell κ := by
  rw [cell_horiz, id_whiskerRight, Category.id_comp]

/-- The cell of a whiskering on the right. -/
theorem cell_whiskerRight {x y z : B} {f f' : x ⟶ y} (θ : f ⟶ f') (g : y ⟶ z) :
    cell (θ ▷ g) = cell θ * arr g := by
  rw [cell_horiz, whiskerLeft_id, Category.comp_id]

/-- The cell of a composite of 1-morphisms. -/
theorem arr_comp {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : arr (f ≫ g) = arr f * arr g := by
  rw [← cell_whiskerLeft, whiskerLeft_id]

/-- A cast in front of a 2-morphism does not change its cell. -/
theorem cell_eqToHom_comp {x y : B} {f f' g : x ⟶ y} (h : f = f') (θ : f' ⟶ g) :
    cell (eqToHom h ≫ θ) = cell θ := by
  subst h
  simp

/-- A cast behind a 2-morphism does not change its cell. -/
theorem cell_comp_eqToHom {x y : B} {f g g' : x ⟶ y} (θ : f ⟶ g) (h : g = g') :
    cell (θ ≫ eqToHom h) = cell θ := by
  subst h
  simp

/-- A cast between two 2-morphisms does not change the cell of their composite. -/
theorem cell_comp_eqToHom_comp {x y : B} {f g g' h : x ⟶ y} (θ : f ⟶ g) (e : g = g')
    (κ : g' ⟶ h) : cell (θ ≫ eqToHom e ≫ κ) = cell θ ++ cell κ := by
  rw [cell_comp, cell_eqToHom_comp]

/-- The source is a unit for the vertical product. -/
theorem arr_vert {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) : arr f ++ cell θ = cell θ := by
  rw [← cell_comp, Category.id_comp]

/-- The target is a unit for the vertical product. -/
theorem vert_arr {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) : cell θ ++ arr g = cell θ := by
  rw [← cell_comp, Category.comp_id]

/-- The source, up to an equality, is a unit for the vertical product. -/
theorem arr_vert_of {x y : B} {f f' g : x ⟶ y} (h : f' = f) (θ : f ⟶ g) :
    arr f' ++ cell θ = cell θ := by
  rw [h, arr_vert]

/-- The target, up to an equality, is a unit for the vertical product. -/
theorem vert_arr_of {x y : B} {f g g' : x ⟶ y} (h : g' = g) (θ : f ⟶ g) :
    cell θ ++ arr g' = cell θ := by
  rw [h, vert_arr]

/-- The horizontal product distributes over the vertical one. -/
theorem horiz_vert {x y z : B} {f f' f'' : x ⟶ y} {g g' g'' : y ⟶ z} (θ : f ⟶ f') (θ' : f' ⟶ f'')
    (κ : g ⟶ g') (κ' : g' ⟶ g'') :
    (cell θ * cell κ) ++ (cell θ' * cell κ') = (cell θ ++ cell θ') * (cell κ ++ cell κ') := by
  simp only [← cell_comp, cell_horiz]
  congr 1
  simp [whisker_exchange_assoc]

/-- The horizontal product of three factors distributes over the vertical one. -/
theorem horiz_vert_triple {x y z t : B} {f f' f'' : x ⟶ y} {g g' g'' : y ⟶ z} {h h' h'' : z ⟶ t}
    (θ : f ⟶ f') (θ' : f' ⟶ f'') (κ : g ⟶ g') (κ' : g' ⟶ g'') (ρ : h ⟶ h') (ρ' : h' ⟶ h'') :
    (cell θ * (cell κ * cell ρ)) ++ (cell θ' * (cell κ' * cell ρ')) =
      (cell θ ++ cell θ') * ((cell κ ++ cell κ') * (cell ρ ++ cell ρ')) := by
  rw [cell_horiz κ ρ, cell_horiz κ' ρ', horiz_vert, ← cell_horiz κ ρ, ← cell_horiz κ' ρ',
    horiz_vert]

/-- If a 2-morphism is a vertical product as a cell, then so are its whiskerings. -/
theorem whisker_of_eq {w x y z : B} {f g p p' q q' : x ⟶ y} {θ : f ⟶ g} {κ : p ⟶ p'} {ρ : q ⟶ q'}
    (e : cell θ = cell κ ++ cell ρ) (F : w ⟶ x) (G : y ⟶ z) :
    arr F * (cell θ * arr G) = (arr F * (cell κ * arr G)) ++ (arr F * (cell ρ * arr G)) := by
  have hpq : p' = q := by
    have : (⟨x, y, f, g, θ⟩ : TotalCell B) ∈ cell κ ++ cell ρ := e ▸ rfl
    generalize (⟨x, y, f, g, θ⟩ : TotalCell B) = c at this
    obtain ⟨θ, κ, hθ, hκ⟩ := this
    cases hθ
    cases hκ
    rfl
  subst hpq
  rw [← cell_comp] at e
  rw [horiz_vert_triple, ← cell_comp, ← cell_comp, ← cell_comp, e, Category.comp_id,
    Category.comp_id]

section

variable {a x y z x' y' : B}

/-- The cell of a composite of three 2-morphisms with casts between them. -/
theorem cell_comp_casts {f g g' h h' l : x ⟶ y} (θ : f ⟶ g) (e : g = g') (κ : g' ⟶ h)
    (e' : h = h') (ρ : h' ⟶ l) :
    cell (θ ≫ eqToHom e ≫ κ ≫ eqToHom e' ≫ ρ) = cell θ ++ (cell κ ++ cell ρ) := by
  rw [cell_comp_eqToHom_comp, cell_comp_eqToHom_comp]

/-- Composition with a 1-morphism on the left respects vertical products. -/
theorem arr_horiz_vert_of {f g g' h : x ⟶ y} (F : a ⟶ x) (θ : f ⟶ g) (e : g = g') (κ : g' ⟶ h) :
    arr F * (cell θ ++ cell κ) = (arr F * cell θ) ++ (arr F * cell κ) := by
  subst e
  rw [← cell_comp, ← cell_whiskerLeft, whiskerLeft_comp, cell_comp, cell_whiskerLeft,
    cell_whiskerLeft]

/-- Composition with a 1-morphism on the right respects vertical products. -/
theorem vert_horiz_arr_of {f g g' h : x ⟶ y} (θ : f ⟶ g) (e : g = g') (κ : g' ⟶ h) (G : y ⟶ z) :
    (cell θ ++ cell κ) * arr G = (cell θ * arr G) ++ (cell κ * arr G) := by
  subst e
  rw [← cell_comp, ← cell_whiskerRight, comp_whiskerRight, cell_comp, cell_whiskerRight,
    cell_whiskerRight]

/-- Composition with a 1-morphism on the left respects vertical products of three 2-morphisms. -/
theorem arr_horiz_vert_triple {f g g' h h' l : x ⟶ y} (F : a ⟶ x) (θ : f ⟶ g) (e : g = g')
    (κ : g' ⟶ h) (e' : h = h') (ρ : h' ⟶ l) : arr F * (cell θ ++ (cell κ ++ cell ρ)) =
      (arr F * cell θ) ++ ((arr F * cell κ) ++ (arr F * cell ρ)) := by
  subst e e'
  rw [← arr_horiz_vert_of F κ rfl, ← cell_comp, arr_horiz_vert_of F θ rfl]

/-- Composition with a 1-morphism on the right respects vertical products of three 2-morphisms. -/
theorem vert_horiz_arr_triple {f g g' h h' l : x ⟶ y} (θ : f ⟶ g) (e : g = g') (κ : g' ⟶ h)
    (e' : h = h') (ρ : h' ⟶ l) (G : y ⟶ z) : (cell θ ++ (cell κ ++ cell ρ)) * arr G =
      (cell θ * arr G) ++ ((cell κ * arr G) ++ (cell ρ * arr G)) := by
  subst e e'
  rw [← vert_horiz_arr_of κ rfl, ← cell_comp, vert_horiz_arr_of θ rfl]

/-- Cells that agree after composition with isomorphisms that agree are equal. -/
theorem vert_cancel {f g h : x ⟶ y} {f' g' h' : x' ⟶ y'} {θ : f ⟶ g} {θ' : f' ⟶ g'} {e : g ≅ h}
    {e' : g' ≅ h'} (he : cell e.hom = cell e'.hom)
    (H : cell θ ++ cell e.hom = cell θ' ++ cell e'.hom) : cell θ = cell θ' := by
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 he
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := Iso.ext (eq_of_heq h₃)
  have h := congrArg (· ++ cell e.inv) H
  simp only [vert_assoc] at h
  rwa [← cell_comp, e.hom_inv_id, vert_arr, vert_arr] at h

end

/-- An isomorphism whose cell is idempotent is an identity. -/
theorem cell_eq_arr_of_idem {x y : B} {f g : x ⟶ y} (e : f ≅ g)
    (h : cell e.hom = cell e.hom ++ cell e.hom) : cell e.hom = arr f := by
  have hfg : f = g := by
    have : (⟨x, y, f, g, e.hom⟩ : TotalCell B) ∈ cell e.hom ++ cell e.hom := h ▸ rfl
    generalize hc : (⟨x, y, f, g, e.hom⟩ : TotalCell B) = c at this
    obtain ⟨θ, κ, hθ, hκ⟩ := this
    cases hθ
    exact (dom_eq (congrArg ({·}) hκ : cell κ = cell e.hom)).symm
  subst hfg
  rw [← cell_comp] at h
  rw [show e.hom = 𝟙 f from (cancel_epi e.hom).1 (by rw [← cell_injective h, Category.comp_id])]

section Strict

variable [Strict B]

/-- The horizontal product is associative. -/
theorem horiz_assoc (S T U : Cells B) : (S * T) * U = S * (T * U) := by
  have key {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (θ : f ⟶ f') (κ : g ⟶ g')
      (ρ : h ⟶ h') : (⟨a, d, _, _, (θ ▷ g ≫ f' ◁ κ) ▷ h ≫ (f' ≫ g') ◁ ρ⟩ : TotalCell B) =
        ⟨a, d, _, _, θ ▷ (g ≫ h) ≫ f' ◁ (κ ▷ h ≫ g' ◁ ρ)⟩ := by
    refine Set.singleton_injective (?_ : cell _ = cell _)
    rw [show (θ ▷ g ≫ f' ◁ κ) ▷ h ≫ (f' ≫ g') ◁ ρ =
      (α_ _ _ _).hom ≫ (θ ▷ (g ≫ h) ≫ f' ◁ (κ ▷ h ≫ g' ◁ ρ)) ≫ (α_ _ _ _).inv by
        simp, Strict.associator_eqToIso, Strict.associator_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, cell_eqToHom_comp, cell_comp_eqToHom]
  ext c
  constructor
  · rintro ⟨_, ρ, ⟨θ, κ, hθ, hκ⟩, hρ⟩
    rw [key]
    exact ⟨θ, _, hθ, ⟨κ, ρ, hκ, hρ⟩⟩
  · rintro ⟨θ, _, hθ, ⟨κ, ρ, hκ, hρ⟩⟩
    rw [← key]
    exact ⟨_, ρ, ⟨θ, κ, hθ, hκ⟩, hρ⟩

/-- Identities are left units for the horizontal product. -/
theorem arr_id_horiz {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) : arr (𝟙 x) * cell θ = cell θ := by
  rw [← cell_whiskerLeft, id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, cell_eqToHom_comp, cell_comp_eqToHom]

/-- Identities are right units for the horizontal product. -/
theorem horiz_arr_id {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) : cell θ * arr (𝟙 y) = cell θ := by
  rw [← cell_whiskerRight, whiskerRight_id, Strict.rightUnitor_eqToIso,
    Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, cell_eqToHom_comp, cell_comp_eqToHom]

/-- Two 2-morphisms side by side, with a 1-morphism on each side, may be composed in either order.
The objects between them need only agree up to an equality. -/
theorem exchange_whisker {w x x₁ y y₁ z z₁ t : B} (hx : x = x₁) (hy : y = y₁) (hz : z = z₁)
    (F : w ⟶ x) {f f' : x₁ ⟶ y} {g g' : y₁ ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g') (G : z₁ ⟶ t) :
    (arr F * (cell θ * (arr g * arr G))) ++ (arr F * (arr f' * (cell κ * arr G))) =
      (arr F * (arr f * (cell κ * arr G))) ++ (arr F * (cell θ * (arr g' * arr G))) := by
  subst hx hy hz
  simp only [← horiz_assoc _ _ (arr G)]
  rw [← cell_whiskerRight θ g, ← cell_whiskerLeft f' κ, ← cell_whiskerLeft f κ,
    ← cell_whiskerRight θ g']
  simp only [horiz_assoc]
  rw [horiz_vert_triple, horiz_vert_triple, ← cell_comp (θ ▷ g), ← cell_comp (f ◁ κ),
    whisker_exchange]

end Strict

/-- Functors into categories of 1-morphisms with equal cells are equal, up to an equality of the
objects. -/
theorem heq_functor {A : Type u₂} [Category.{v₂} A] {x y x' y' : B} {P : A ⥤ (x ⟶ y)}
    {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : ∀ {a b : A} (α : a ⟶ b), cell (P.map α) = cell (Q.map α)) : P ≍ Q := by
  subst hx hy
  refine heq_of_eq (CategoryTheory.Functor.ext
    (fun a => dom_eq (h (𝟙 a))) fun a b α => cell_injective ?_)
  rw [cell_eqToHom_comp, cell_comp_eqToHom, h]

/-- Functors into categories of 1-morphisms that are equal up to an equality of the objects have
equal cells. -/
theorem cell_functor {A : Type u₂} [Category.{v₂} A] {x y x' y' : B} {P : A ⥤ (x ⟶ y)}
    {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : P ≍ Q) {a b : A} (α : a ⟶ b) :
    cell (P.map α) = cell (Q.map α) := by
  subst hx hy
  obtain rfl := eq_of_heq h
  rfl

end FurtherProofs.GrayCategories
