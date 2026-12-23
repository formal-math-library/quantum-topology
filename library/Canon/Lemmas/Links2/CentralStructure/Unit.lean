/-
The half-braidings of a central structure with the unit object.
-/
import Canon.Published2.CentralStructure

/-!
# Central structures and the unit object

## Main results

* `Published2.CentralStructure.iso_unit`: the half-braiding of an object with the unit object is the
  canonical isomorphism.
-/

namespace Published2.CentralStructure

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

/-- An isomorphism that passes an object through a copy `I` of the unit object is the canonical one
when it is compatible with the multiplication of `I`. -/
private theorem eq_of_mul {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {y I : D}
    (t : y ⊗ I ≅ I ⊗ y) (e : 𝟙_ D ≅ I) (m : I ⊗ I ⟶ I) (he : e.hom ▷ I ≫ m = (λ_ I).hom)
    (h : y ◁ m ≫ t.hom = (α_ y I I).inv ≫ t.hom ▷ I ≫ (α_ I y I).hom ≫ I ◁ t.hom ≫
      (α_ I I y).inv ≫ m ▷ y) :
    y ◁ e.hom ≫ t.hom = (ρ_ y).hom ≫ (λ_ y).inv ≫ e.hom ▷ y := by
  let s : y ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ y := y ◁ e.hom ≫ t.hom ≫ e.inv ▷ y
  have hs : y ◁ e.hom ≫ t.hom = s ≫ e.hom ▷ y := by simp [s]
  have h₁ : y ◁ (λ_ I).hom ≫ t.hom =
      (α_ y (𝟙_ D) I).inv ≫ (s ≫ (λ_ y).hom) ▷ I ≫ t.hom := by
    calc y ◁ (λ_ I).hom ≫ t.hom = y ◁ e.hom ▷ I ≫ y ◁ m ≫ t.hom := by
          rw [← he, whiskerLeft_comp, Category.assoc]
      _ = 𝟙 _ ⊗≫ (y ◁ e.hom ≫ t.hom) ▷ I ⊗≫ I ◁ t.hom ⊗≫ m ▷ y := by
          rw [h]
          monoidal
      _ = 𝟙 _ ⊗≫ s ▷ I ⊗≫ (e.hom ▷ (y ⊗ I) ≫ I ◁ t.hom) ⊗≫ m ▷ y := by
          rw [hs]
          monoidal
      _ = 𝟙 _ ⊗≫ s ▷ I ⊗≫ 𝟙_ D ◁ t.hom ⊗≫ (e.hom ▷ I ≫ m) ▷ y := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [he]
          monoidal
  have h₂ : (s ≫ (λ_ y).hom) ▷ I = (ρ_ y).hom ▷ I := by
    rw [← cancel_epi (α_ y (𝟙_ D) I).inv, triangle_assoc_comp_right, ← cancel_mono t.hom, h₁,
      Category.assoc]
  have h₃ : s ≫ (λ_ y).hom = (ρ_ y).hom := by
    rw [← whiskerRight_iff, ← cancel_mono (y ◁ e.hom), ← whisker_exchange, ← whisker_exchange, h₂]
  rw [hs, ← h₃, Category.assoc s, Iso.hom_inv_id_assoc]

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : B ⥤ D} [F.Monoidal]
  (τ : CentralStructure F)

theorem whiskerLeft_iso_hom (y : D) {x x' : B} (f : x ⟶ x') :
    y ◁ F.map f ≫ (τ.iso y x').hom = (τ.iso y x).hom ≫ F.map f ▷ y := by
  simpa using τ.iso_naturality (𝟙 y) f

theorem whiskerRight_iso_hom {y y' : D} (g : y ⟶ y') (x : B) :
    g ▷ F.obj x ≫ (τ.iso y' x).hom = (τ.iso y x).hom ≫ F.obj x ◁ g := by
  simpa using τ.iso_naturality g (𝟙 x)

/-- The half-braiding with the unit object of `B` is given by the unit isomorphisms. -/
theorem iso_unit (y : D) :
    y ◁ ε F ≫ (τ.iso y (𝟙_ B)).hom = (ρ_ y).hom ≫ (λ_ y).inv ≫ ε F ▷ y := by
  refine eq_of_mul (τ.iso y (𝟙_ B)) (Functor.Monoidal.εIso F)
    (μ F (𝟙_ B) (𝟙_ B) ≫ F.map (λ_ (𝟙_ B)).hom) (left_unitality F (𝟙_ B)).symm ?_
  rw [whiskerLeft_comp, Category.assoc, τ.whiskerLeft_iso_hom, ← Category.assoc, τ.tensor_iso]
  simp

end Published2.CentralStructure
