import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Two anticommuting actions

Let the square of an object `L` of a monoidal category be the unit, and let `L` act on an object in
two ways. The first action followed by the second is an endomorphism of the object. We compute it
when the actions anticommute, and find anticommuting actions on a tensor product of two objects on
which `L` acts.

## Main definitions

* `FurtherProofs.EmergentFermions.actTwice`: two actions as an endomorphism.
* `FurtherProofs.EmergentFermions.actFirst`, `FurtherProofs.EmergentFermions.actSecond`: the
  actions on a tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {L X Y Z : M} {d : L ⊗ L ≅ 𝟙_ M}

theorem whisker_square
    (hd : d.hom ▷ L ≫ (λ_ L).hom = (α_ L L L).hom ≫ L ◁ d.hom ≫ (ρ_ L).hom) :
    (ρ_ L).inv ≫ L ◁ d.inv ≫ (α_ L L L).inv ≫ d.hom ▷ L ≫ (λ_ L).hom = 𝟙 L := by
  rw [hd]
  simp

theorem eq_of_whiskerRight_eq (d : L ⊗ L ≅ 𝟙_ M) {f g : X ⟶ Y} (h : f ▷ L = g ▷ L) : f = g := by
  have h1 (f : X ⟶ Y) : f = 𝟙 _ ⊗≫ X ◁ d.inv ⊗≫ f ▷ L ▷ L ⊗≫ Y ◁ d.hom ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ X ◁ d.inv ⊗≫ (f ▷ (L ⊗ L) ≫ Y ◁ d.hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp [monoidalComp]
      _ = _ := by monoidal
  rw [h1 f, h, ← h1]

/-- The endomorphism by which the unit, as the square of `L`, acts through two actions of `L`. -/
def actTwice (d : L ⊗ L ≅ 𝟙_ M) (A B : Z ⊗ L ⟶ Z) : Z ⟶ Z :=
  (ρ_ Z).inv ≫ Z ◁ d.inv ≫ (α_ Z L L).inv ≫ A ▷ L ≫ B

theorem comp_actTwice (A B C : Z ⊗ L ⟶ Z) :
    C ≫ actTwice d A B = 𝟙 _ ⊗≫ Z ◁ L ◁ d.inv ⊗≫ (C ▷ L ≫ A) ▷ L ≫ B := by
  calc
    _ = 𝟙 _ ⊗≫ (C ▷ 𝟙_ M ≫ Z ◁ d.inv) ⊗≫ A ▷ L ≫ B := by
      rw [actTwice]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- An object acts on a tensor product through the second factor. -/
def actSecond (X : M) (t : Y ⊗ L ⟶ Y) : (X ⊗ Y) ⊗ L ⟶ X ⊗ Y :=
  (α_ X Y L).hom ≫ X ◁ t

/-- An object acts on a tensor product through the first factor. -/
def actFirst [BraidedCategory M] (t : X ⊗ L ⟶ X) (Y : M) : (X ⊗ Y) ⊗ L ⟶ X ⊗ Y :=
  (α_ X Y L).hom ≫ X ◁ (β_ Y L).hom ≫ (α_ X L Y).inv ≫ t ▷ Y

variable [Preadditive M] [Linear ℂ M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {z : ℂ}

section Anticommuting

variable {A B : Z ⊗ L ⟶ Z}

theorem comp_actTwice_self
    (hd : d.hom ▷ L ≫ (λ_ L).hom = (α_ L L L).hom ≫ L ◁ d.hom ≫ (ρ_ L).hom)
    (hA : A ▷ L ≫ A = z • (α_ Z L L).hom ≫ Z ◁ d.hom ≫ (ρ_ Z).hom) :
    A ≫ actTwice d A B = z • B := by
  rw [comp_actTwice, hA]
  calc
    _ = z • (Z ◁ ((ρ_ L).inv ≫ L ◁ d.inv ≫ (α_ L L L).inv ≫ d.hom ▷ L ≫ (λ_ L).hom) ≫ B) := by
      simp [monoidalComp]
    _ = _ := by
      rw [whisker_square hd, MonoidalCategory.whiskerLeft_id, Category.id_comp]

theorem actTwice_whiskerRight_comp
    (hA : A ▷ L ≫ A = z • (α_ Z L L).hom ≫ Z ◁ d.hom ≫ (ρ_ Z).hom)
    (h : A ▷ L ≫ B = -(B ▷ L ≫ A)) : actTwice d A B ▷ L ≫ A = -(z • B) := by
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ d.inv ▷ L ⊗≫ A ▷ L ▷ L ≫ B ▷ L ≫ A := by
      rw [actTwice]
      monoidal
    _ = -(𝟙 _ ⊗≫ Z ◁ d.inv ▷ L ⊗≫ (A ▷ L ≫ A) ▷ L ≫ B) := by
      rw [← neg_eq_iff_eq_neg.2 h]
      simp [monoidalComp]
    _ = _ := by
      rw [hA]
      simp [monoidalComp]

/-- If two actions anticommute and the maps from the unit are invariant, those from `L` change
their sign. -/
theorem comp_actTwice_eq_neg [Mono A]
    (hd : d.hom ▷ L ≫ (λ_ L).hom = (α_ L L L).hom ≫ L ◁ d.hom ≫ (ρ_ L).hom)
    (hA : A ▷ L ≫ A = z • (α_ Z L L).hom ≫ Z ◁ d.hom ≫ (ρ_ Z).hom)
    (h : A ▷ L ≫ B = -(B ▷ L ≫ A)) (h1 : ∀ f : 𝟙_ M ⟶ Z, f ≫ actTwice d A B = f) (g : L ⟶ Z) :
    g ≫ actTwice d A B = -g := by
  apply eq_of_whiskerRight_eq d
  have h2 := h1 (d.inv ≫ g ▷ L ≫ A)
  simp only [Category.assoc, cancel_epi] at h2
  rw [← cancel_mono A, comp_whiskerRight, Category.assoc, actTwice_whiskerRight_comp hA h,
    ← comp_actTwice_self hd hA, Preadditive.comp_neg, h2, ← Preadditive.neg_comp]
  congr 1
  exact (tensorRight L).map_neg.symm

end Anticommuting

theorem actSecond_actSecond {t : Y ⊗ L ⟶ Y}
    (ht : t ▷ L ≫ t = z • (α_ Y L L).hom ≫ Y ◁ d.hom ≫ (ρ_ Y).hom) :
    actSecond X t ▷ L ≫ actSecond X t =
      z • (α_ (X ⊗ Y) L L).hom ≫ (X ⊗ Y) ◁ d.hom ≫ (ρ_ (X ⊗ Y)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (t ▷ L ≫ t) := by
      simp only [actSecond]
      monoidal
    _ = _ := by
      rw [ht]
      simp [monoidalComp]

variable [BraidedCategory M]

theorem actFirst_actFirst {t : X ⊗ L ⟶ X}
    (ht : t ▷ L ≫ t = z • (α_ X L L).hom ≫ X ◁ d.hom ≫ (ρ_ X).hom) :
    actFirst t Y ▷ L ≫ actFirst t Y =
      z • (α_ (X ⊗ Y) L L).hom ≫ (X ⊗ Y) ◁ d.hom ≫ (ρ_ (X ⊗ Y)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y L).hom ▷ L ⊗≫ (t ▷ (Y ⊗ L) ≫ X ◁ (β_ Y L).hom) ⊗≫ t ▷ Y := by
      simp only [actFirst]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y (L ⊗ L)).hom ⊗≫ (t ▷ L ≫ t) ▷ Y := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = z • (𝟙 _ ⊗≫ X ◁ ((β_ Y (L ⊗ L)).hom ≫ d.hom ▷ Y) ⊗≫ 𝟙 _) := by
      rw [ht]
      simp [monoidalComp]
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_right]
      simp [monoidalComp]

theorem actSecond_actFirst (hβ : (β_ L L).hom = z • 𝟙 (L ⊗ L)) (t : X ⊗ L ⟶ X) (u : Y ⊗ L ⟶ Y) :
    actSecond X u ▷ L ≫ actFirst t Y = z • actFirst t Y ▷ L ≫ actSecond X u := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ L ≫ (β_ Y L).hom) ⊗≫ t ▷ Y := by
      simp only [actFirst, actSecond]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ (β_ L L).hom ⊗≫ (β_ Y L).hom ▷ L) ⊗≫ ((X ⊗ L) ◁ u ≫ t ▷ Y) := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = z • (𝟙 _ ⊗≫ X ◁ ((β_ Y L).hom ▷ L) ⊗≫ (t ▷ (Y ⊗ L) ≫ X ◁ u)) := by
      rw [hβ, whisker_exchange]
      simp [monoidalComp]
    _ = _ := by
      congr 1
      simp only [actFirst, actSecond]
      monoidal

end FurtherProofs.EmergentFermions
