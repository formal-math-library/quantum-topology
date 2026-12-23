import Canon.Lemmas.FurtherProofs.UniversalMonoid.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# The universal monoid of the 2-morphisms of a bicategory

All 2-morphisms of a bicategory `B` have elements in one monoid, the universal monoid of the
disjoint union of its categories of 1-morphisms.  Whiskerings act on it by homomorphisms.  When `B`
is strict the associators and unitors become `1`, so that equations between pasted 2-morphisms are
equations between products of whiskered ones.

* `Cells B`: the monoid.
* `Cells.cell η`: the element of a 2-morphism.
* `Cells.lift`: the homomorphism of a compatible family of functors to a monoid.
* `Cells.left f`, `Cells.right g`: the homomorphisms of the whiskerings.
-/

universe w₁ w v u

open CategoryTheory Bicategory

namespace FurtherProofs

variable (B : Type u) [Bicategory.{w, v} B]

/-- The universal monoid of the 2-morphisms of a bicategory. -/
abbrev Cells := UniversalMonoid (Σ ab : B × B, (ab.1 ⟶ ab.2))

namespace Cells

variable {B}

/-- The element of a 2-morphism. -/
def cell {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : Cells B :=
  UniversalMonoid.word (Sigma.SigmaHom.mk (C := fun ab : B × B => (ab.1 ⟶ ab.2)) (i := (a, b)) η)

section

variable {a b c : B}

theorem cell_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : cell (η ≫ θ) = cell η * cell θ :=
  UniversalMonoid.word_comp (C := Σ ab : B × B, (ab.1 ⟶ ab.2)) (f := ⟨(a, b), f⟩)
    (g := ⟨(a, b), g⟩) (h := ⟨(a, b), h⟩) (Sigma.SigmaHom.mk (i := (a, b)) η)
    (Sigma.SigmaHom.mk (i := (a, b)) θ)

theorem cell_id (f : a ⟶ b) : cell (𝟙 f) = 1 :=
  UniversalMonoid.word_id (C := Σ ab : B × B, (ab.1 ⟶ ab.2)) ⟨(a, b), f⟩

theorem cell_eqToHom {f g : a ⟶ b} (h : f = g) : cell (eqToHom h) = 1 := by
  subst h; exact cell_id f

theorem cell_injective {f g : a ⟶ b} : Function.Injective (cell : (f ⟶ g) → Cells B) := by
  intro η θ h
  have h := UniversalMonoid.word_injective h
  injection h

theorem cell_inj {f g : a ⟶ b} {η θ : f ⟶ g} : cell η = cell θ ↔ η = θ := cell_injective.eq_iff

/-- 2-morphisms that are equal up to the names of their ends have the same element. -/
theorem cell_heq {a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (h : HEq η η') :
    cell η = cell η' := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rw [eq_of_heq h]

/-- 2-morphisms with equal ends and the same element are equal up to the names of their ends. -/
theorem heq_of_cell {a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (h : cell η = cell η') :
    HEq η η' := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg
  exact heq_of_eq (cell_injective h)

end

section Lift

variable {M : Type w₁} [Monoid M] (m : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → M)

/-- A map of 2-morphisms on the disjoint union of the categories of 1-morphisms. -/
private def onSigma : ∀ {x y : Σ ab : B × B, (ab.1 ⟶ ab.2)}, (x ⟶ y) → M
  | _, _, .mk η => m η

variable (hc : ∀ {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h), m (η ≫ θ) = m η * m θ)
  (hi : ∀ {a b : B} (f : a ⟶ b), m (𝟙 f) = 1)

/-- The homomorphism given by functors from all categories of 1-morphisms to a monoid. -/
def lift : Cells B →* M :=
  UniversalMonoid.lift (fun η => onSigma m η)
    (fun η θ => by cases η; cases θ; exact hc _ _) (fun f => hi f.2)

theorem lift_cell {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : lift m hc hi (cell η) = m η := rfl

end Lift

/-- Homomorphisms that agree on the elements of 2-morphisms are equal. -/
theorem hom_ext {M : Type w₁} [Monoid M] {φ ψ : Cells B →* M}
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), φ (cell η) = ψ (cell η)) : φ = ψ :=
  UniversalMonoid.hom_ext fun η => by cases η; exact h _

section Whisker

variable {a b c d : B}

open Classical in
/-- The element of `f ◁ η` when this is defined, and `1` otherwise. -/
private noncomputable def leftCell (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) : Cells B :=
  if e : b = c then by subst e; exact cell (f ◁ η) else 1

private theorem leftCell_self (f : a ⟶ b) {g h : b ⟶ d} (η : g ⟶ h) :
    leftCell f η = cell (f ◁ η) := dif_pos rfl

private theorem leftCell_of_ne (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) (e : b ≠ c) :
    leftCell f η = 1 := dif_neg e

/-- Whiskering on the left by `f`, as a homomorphism; it sends the 2-morphisms that cannot be
whiskered by `f` to `1`. -/
noncomputable def left (f : a ⟶ b) : Cells B →* Cells B :=
  lift (fun η => leftCell f η)
    (fun {c _ _ _ _} η θ => by
      by_cases e : b = c
      · subst e; simp only [leftCell_self, whiskerLeft_comp, cell_comp]
      · simp only [leftCell_of_ne f _ e, mul_one])
    (fun {c _} g => by
      by_cases e : b = c
      · subst e; rw [leftCell_self, whiskerLeft_id, cell_id]
      · rw [leftCell_of_ne f _ e])

theorem left_cell (f : a ⟶ b) {g h : b ⟶ d} (η : g ⟶ h) : left f (cell η) = cell (f ◁ η) :=
  leftCell_self f η

theorem left_cell_of_ne (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) (e : b ≠ c) :
    left f (cell η) = 1 := leftCell_of_ne f η e

open Classical in
/-- The element of `η ▷ f` when this is defined, and `1` otherwise. -/
private noncomputable def rightCell (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) : Cells B :=
  if e : d = a then by subst e; exact cell (η ▷ f) else 1

private theorem rightCell_self (f : a ⟶ b) {g h : c ⟶ a} (η : g ⟶ h) :
    rightCell f η = cell (η ▷ f) := dif_pos rfl

private theorem rightCell_of_ne (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) (e : d ≠ a) :
    rightCell f η = 1 := dif_neg e

/-- Whiskering on the right by `f`, as a homomorphism; it sends the 2-morphisms that cannot be
whiskered by `f` to `1`. -/
noncomputable def right (f : a ⟶ b) : Cells B →* Cells B :=
  lift (fun η => rightCell f η)
    (fun {_ d _ _ _} η θ => by
      by_cases e : d = a
      · subst e; simp only [rightCell_self, comp_whiskerRight, cell_comp]
      · simp only [rightCell_of_ne f _ e, mul_one])
    (fun {_ d} g => by
      by_cases e : d = a
      · subst e; rw [rightCell_self, id_whiskerRight, cell_id]
      · rw [rightCell_of_ne f _ e])

theorem right_cell (f : a ⟶ b) {g h : c ⟶ a} (η : g ⟶ h) : right f (cell η) = cell (η ▷ f) :=
  rightCell_self f η

theorem right_cell_of_ne (f : a ⟶ b) {g h : c ⟶ d} (η : g ⟶ h) (e : d ≠ a) :
    right f (cell η) = 1 := rightCell_of_ne f η e

/-- The exchange law. -/
theorem exchange {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    left f (cell θ) * right g' (cell η) = right g (cell η) * left f' (cell θ) := by
  rw [left_cell, left_cell, right_cell, right_cell, ← cell_comp, ← cell_comp, whisker_exchange]

end Whisker

section Strict

variable [Bicategory.Strict B] {a b c d : B}

theorem cell_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : cell (α_ f g h).hom = 1 := by
  rw [Bicategory.Strict.associator_eqToIso]; exact cell_eqToHom (Bicategory.Strict.assoc f g h)

theorem cell_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : cell (α_ f g h).inv = 1 := by
  rw [Bicategory.Strict.associator_eqToIso]
  exact cell_eqToHom (Bicategory.Strict.assoc f g h).symm

theorem cell_leftUnitor_hom (f : a ⟶ b) : cell (λ_ f).hom = 1 := by
  rw [Bicategory.Strict.leftUnitor_eqToIso]; exact cell_eqToHom (Bicategory.Strict.id_comp f)

theorem cell_leftUnitor_inv (f : a ⟶ b) : cell (λ_ f).inv = 1 := by
  rw [Bicategory.Strict.leftUnitor_eqToIso]; exact cell_eqToHom (Bicategory.Strict.id_comp f).symm

theorem cell_rightUnitor_hom (f : a ⟶ b) : cell (ρ_ f).hom = 1 := by
  rw [Bicategory.Strict.rightUnitor_eqToIso]; exact cell_eqToHom (Bicategory.Strict.comp_id f)

theorem cell_rightUnitor_inv (f : a ⟶ b) : cell (ρ_ f).inv = 1 := by
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  exact cell_eqToHom (Bicategory.Strict.comp_id f).symm

theorem cell_comp_whiskerLeft (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    cell ((f ≫ g) ◁ η) = cell (f ◁ g ◁ η) := by
  rw [comp_whiskerLeft, cell_comp, cell_comp, cell_associator_hom, cell_associator_inv, one_mul,
    mul_one]

theorem cell_whiskerRight_comp {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    cell (η ▷ (g ≫ h)) = cell (η ▷ g ▷ h) := by
  rw [whiskerRight_comp, cell_comp, cell_comp, cell_associator_hom, cell_associator_inv, one_mul,
    mul_one]

theorem cell_whisker_assoc (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    cell ((f ◁ η) ▷ h) = cell (f ◁ η ▷ h) := by
  rw [whisker_assoc, cell_comp, cell_comp, cell_associator_hom, cell_associator_inv, one_mul,
    mul_one]

theorem cell_id_whiskerLeft {f g : a ⟶ b} (η : f ⟶ g) : cell (𝟙 a ◁ η) = cell η := by
  rw [id_whiskerLeft, cell_comp, cell_comp, cell_leftUnitor_hom, cell_leftUnitor_inv, one_mul,
    mul_one]

theorem cell_whiskerRight_id {f g : a ⟶ b} (η : f ⟶ g) : cell (η ▷ 𝟙 b) = cell η := by
  rw [whiskerRight_id, cell_comp, cell_comp, cell_rightUnitor_hom, cell_rightUnitor_inv, one_mul,
    mul_one]

/-- Whiskering by a composite is whiskering twice. -/
theorem left_comp (f : a ⟶ b) (g : b ⟶ c) : left (f ≫ g) = (left f).comp (left g) :=
  hom_ext fun {x _ _ _} η => by
    by_cases e : c = x
    · subst e
      rw [MonoidHom.comp_apply, left_cell, left_cell, left_cell, cell_comp_whiskerLeft]
    · rw [MonoidHom.comp_apply, left_cell_of_ne _ _ e, left_cell_of_ne _ _ e, map_one]

/-- Whiskering by a composite is whiskering twice. -/
theorem right_comp (f : a ⟶ b) (g : b ⟶ c) : right (f ≫ g) = (right g).comp (right f) :=
  hom_ext fun {_ y _ _} η => by
    by_cases e : y = a
    · subst e
      rw [MonoidHom.comp_apply, right_cell, right_cell, right_cell, cell_whiskerRight_comp]
    · rw [MonoidHom.comp_apply, right_cell_of_ne _ _ e, right_cell_of_ne _ _ e, map_one]

/-- Whiskering on the left commutes with whiskering on the right. -/
theorem left_right (f : a ⟶ b) (g : c ⟶ d) :
    (left f).comp (right g) = (right g).comp (left f) :=
  hom_ext fun {x y _ _} η => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    by_cases e : b = x <;> by_cases e' : y = c
    · subst e; subst e'
      rw [left_cell, right_cell, left_cell, right_cell, cell_whisker_assoc]
    · subst e
      rw [left_cell, right_cell_of_ne _ _ e', right_cell_of_ne _ _ e', map_one]
    · subst e'
      rw [right_cell, left_cell_of_ne _ _ e, left_cell_of_ne _ _ e, map_one]
    · rw [left_cell_of_ne _ _ e, right_cell_of_ne _ _ e', map_one, map_one]

theorem left_comp_apply (f : a ⟶ b) (g : b ⟶ c) (x : Cells B) :
    left (f ≫ g) x = left f (left g x) := by
  rw [left_comp, MonoidHom.comp_apply]

theorem right_comp_apply (f : a ⟶ b) (g : b ⟶ c) (x : Cells B) :
    right (f ≫ g) x = right g (right f x) := by
  rw [right_comp, MonoidHom.comp_apply]

theorem left_right_apply (f : a ⟶ b) (g : c ⟶ d) (x : Cells B) :
    left f (right g x) = right g (left f x) :=
  DFunLike.congr_fun (left_right f g) x

theorem left_id_cell {f g : a ⟶ b} (η : f ⟶ g) : left (𝟙 a) (cell η) = cell η := by
  rw [left_cell, cell_id_whiskerLeft]

theorem right_id_cell {f g : a ⟶ b} (η : f ⟶ g) : right (𝟙 b) (cell η) = cell η := by
  rw [right_cell, cell_whiskerRight_id]

/-- The object that a 1-morphism starts from may be renamed. -/
theorem left_eqToHom_comp (h : a = b) (f : b ⟶ c) : left (eqToHom h ≫ f) = left f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.id_comp]

theorem left_comp_eqToHom (f : a ⟶ b) (h : b = c) : left (f ≫ eqToHom h) = left f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.comp_id]

theorem right_eqToHom_comp (h : a = b) (f : b ⟶ c) : right (eqToHom h ≫ f) = right f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.id_comp]

theorem right_comp_eqToHom (f : a ⟶ b) (h : b = c) : right (f ≫ eqToHom h) = right f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.comp_id]

theorem left_eqToHom_cell (h : a = b) {f g : b ⟶ c} (η : f ⟶ g) :
    left (eqToHom h) (cell η) = cell η := by
  subst h; exact left_id_cell η

theorem right_eqToHom_cell (h : b = c) {f g : a ⟶ b} (η : f ⟶ g) :
    right (eqToHom h) (cell η) = cell η := by
  subst h; exact right_id_cell η

end Strict

section

variable {a b a' b' : B}

/-- Whiskering by a 1-morphism does not depend on the names of its ends. -/
theorem left_heq {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f f') :
    left f = left f' := by
  subst ha; subst hb; rw [eq_of_heq h]

/-- Whiskering by a 1-morphism does not depend on the names of its ends. -/
theorem right_heq {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f f') :
    right f = right f' := by
  subst ha; subst hb; rw [eq_of_heq h]

end

end Cells

end FurtherProofs
