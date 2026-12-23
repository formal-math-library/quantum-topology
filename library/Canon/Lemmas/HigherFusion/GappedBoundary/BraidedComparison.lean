/-
Monoidal functors that commute with the interchange are braided.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# A monoidal functor compared with the interchange is braided

Let `H` be a monoidal functor between braided categories and `θ : H (a ⊗ b) ⟶ H a ⊗ H b` a natural
family that is the comparison of `H` when one of `a`, `b` is the unit and that is monoidal for the
interchanges of the middle factors.  Then `θ` is the comparison of `H` everywhere and `H` is
braided: this is the uniqueness in the argument of Eckmann and Hilton.

* `HigherFusion.tensorμ_middle_units`, `HigherFusion.tensorμ_outer_units`: the interchange with
  units.
* `HigherFusion.braiding_eq_of_interchange`: an interchange determines the braiding.
* `HigherFusion.map_braiding_of_interchange`: the functor is braided.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

section Units

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The interchange is trivial when the middle factors are units. -/
theorem tensorμ_middle_units (a d : C) :
    tensorμ a (𝟙_ C) (𝟙_ C) d = 𝟙 _ := by
  have h : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [← cancel_mono (ρ_ (𝟙_ C)).hom, braiding_rightUnitor, Category.id_comp, unitors_equal]
  simp [tensorμ, h]

/-- The interchange with outer factors units is the braiding of the middle ones. -/
theorem tensorμ_outer_units (b c : C) :
    tensorμ (𝟙_ C) b c (𝟙_ C) =
      ((λ_ b).hom ⊗ₘ (ρ_ c).hom) ≫ (β_ b c).hom ≫ ((λ_ c).inv ⊗ₘ (ρ_ b).inv) := by
  calc _ = 𝟙 _ ⊗≫ (β_ b c).hom ⊗≫ 𝟙 _ := by rw [tensorμ]; monoidal
    _ = _ := by monoidal

/-- When a composite `l` is the interchange followed by an isomorphism `r` and the outer factors
are units, the braiding is `l` followed by the inverse of `r`. -/
theorem braiding_eq_of_interchange {a b c d X : C} (ea : 𝟙_ C ≅ a) (ed : 𝟙_ C ≅ d)
    {l : (a ⊗ b) ⊗ c ⊗ d ⟶ X} {r : (a ⊗ c) ⊗ b ⊗ d ⟶ X} {r' : X ⟶ (a ⊗ c) ⊗ b ⊗ d}
    (hr : r ≫ r' = 𝟙 _) (h : l = tensorμ a b c d ≫ r) :
    (β_ b c).hom = ((λ_ b).inv ⊗ₘ (ρ_ c).inv) ≫ ((ea.hom ⊗ₘ 𝟙 b) ⊗ₘ (𝟙 c ⊗ₘ ed.hom)) ≫
      (l ≫ r') ≫ ((ea.inv ⊗ₘ 𝟙 c) ⊗ₘ (𝟙 b ⊗ₘ ed.inv)) ≫ ((λ_ c).hom ⊗ₘ (ρ_ b).hom) := by
  subst h
  simp only [Category.assoc]
  rw [reassoc_of% hr, tensorμ_natural_assoc, tensorμ_outer_units]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom]

end Units

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type u'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']
  (H : B ⥤ B') [H.Monoidal] (θ : ∀ a b : B, H.obj (a ⊗ b) ⟶ H.obj a ⊗ H.obj b)
  (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g))
  (hl : ∀ a, θ a (𝟙_ B) = δ H a (𝟙_ B)) (hr : ∀ b, θ (𝟙_ B) b = δ H (𝟙_ B) b)
  (ht : ∀ a b c d : B, μ H (a ⊗ b) (c ⊗ d) ≫ H.map (tensorμ a b c d) ≫ θ (a ⊗ c) (b ⊗ d) =
    (θ a b ⊗ₘ θ c d) ≫ tensorμ (H.obj a) (H.obj b) (H.obj c) (H.obj d) ≫ (μ H a c ⊗ₘ μ H b d))

omit [BraidedCategory B] in
/-- At the units the comparison moves the unit out. -/
theorem interchange_map_units (b c : B) :
    (δ H (𝟙_ B) b ⊗ₘ δ H c (𝟙_ B)) ≫
        tensorμ (H.obj (𝟙_ B)) (H.obj b) (H.obj c) (H.obj (𝟙_ B)) ≫
          (μ H (𝟙_ B) c ⊗ₘ μ H b (𝟙_ B)) =
      (H.map (λ_ b).hom ⊗ₘ H.map (ρ_ c).hom) ≫ (β_ (H.obj b) (H.obj c)).hom ≫
        (H.map (λ_ c).inv ⊗ₘ H.map (ρ_ b).inv) := by
  have h₁ : δ H (𝟙_ B) b = H.map (λ_ b).hom ≫ (λ_ (H.obj b)).inv ≫ (ε H ⊗ₘ 𝟙 (H.obj b)) := by
    rw [← cancel_mono (μ H (𝟙_ B) b), Functor.Monoidal.δ_μ, Category.assoc, Category.assoc,
      tensorHom_id, left_unitality_inv, ← H.map_comp, Iso.hom_inv_id, H.map_id]
  have h₂ : δ H c (𝟙_ B) = H.map (ρ_ c).hom ≫ (ρ_ (H.obj c)).inv ≫ (𝟙 (H.obj c) ⊗ₘ ε H) := by
    rw [← cancel_mono (μ H c (𝟙_ B)), Functor.Monoidal.δ_μ, Category.assoc, Category.assoc,
      id_tensorHom, right_unitality_inv, ← H.map_comp, Iso.hom_inv_id, H.map_id]
  rw [h₁, h₂, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, tensorμ_natural_assoc, tensorμ_outer_units, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom, left_unitality_inv,
    right_unitality_inv, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [BraidedCategory B] in
/-- With the units in the middle the comparison is trivial. -/
theorem interchange_map_middle (a d : B) :
    (δ H a (𝟙_ B) ⊗ₘ δ H (𝟙_ B) d) ≫
        tensorμ (H.obj a) (H.obj (𝟙_ B)) (H.obj (𝟙_ B)) (H.obj d) ≫
          (μ H a (𝟙_ B) ⊗ₘ μ H (𝟙_ B) d) = 𝟙 _ := by
  have h₁ : δ H (𝟙_ B) d = H.map (λ_ d).hom ≫ (λ_ (H.obj d)).inv ≫ (ε H ⊗ₘ 𝟙 (H.obj d)) := by
    rw [← cancel_mono (μ H (𝟙_ B) d), Functor.Monoidal.δ_μ, Category.assoc, Category.assoc,
      tensorHom_id, left_unitality_inv, ← H.map_comp, Iso.hom_inv_id, H.map_id]
  have h₂ : δ H a (𝟙_ B) = H.map (ρ_ a).hom ≫ (ρ_ (H.obj a)).inv ≫ (𝟙 (H.obj a) ⊗ₘ ε H) := by
    rw [← cancel_mono (μ H a (𝟙_ B)), Functor.Monoidal.δ_μ, Category.assoc, Category.assoc,
      id_tensorHom, right_unitality_inv, ← H.map_comp, Iso.hom_inv_id, H.map_id]
  rw [h₁, h₂, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, tensorμ_natural_assoc, tensorμ_middle_units, Category.id_comp,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_id,
    id_tensorHom, left_unitality_inv, right_unitality_inv, ← H.map_comp, ← H.map_comp,
    Iso.hom_inv_id, Iso.hom_inv_id, H.map_id, H.map_id, id_tensorHom_id]

include hn hl hr ht in
/-- The family is the comparison of `H`. -/
theorem interchange_eq_delta (a b : B) : θ a b = δ H a b := by
  have h := ht a (𝟙_ B) (𝟙_ B) b
  rw [tensorμ_middle_units, hl, hr, H.map_id, Category.id_comp, interchange_map_middle] at h
  have h₀ : θ (a ⊗ 𝟙_ B) (𝟙_ B ⊗ b) = δ H (a ⊗ 𝟙_ B) (𝟙_ B ⊗ b) := by
    rw [← cancel_epi (μ H (a ⊗ 𝟙_ B) (𝟙_ B ⊗ b)), h, Functor.Monoidal.μ_δ]
  have : IsIso (H.map (ρ_ a).inv ⊗ₘ H.map (λ_ b).inv) := inferInstance
  rw [← cancel_mono (H.map (ρ_ a).inv ⊗ₘ H.map (λ_ b).inv), ← hn, h₀, δ_natural]

include hn hl hr ht in
/-- **Uniqueness in Eckmann–Hilton.** The functor is braided. -/
theorem map_braiding_of_interchange (b c : B) :
    μ H b c ≫ H.map (β_ b c).hom = (β_ (H.obj b) (H.obj c)).hom ≫ μ H c b := by
  have h := ht (𝟙_ B) b c (𝟙_ B)
  simp only [interchange_eq_delta H θ hn hl hr ht] at h
  rw [interchange_map_units, tensorμ_outer_units, ← cancel_mono (μ H _ _)] at h
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, μ_natural, H.map_comp] at h
  rw [← μ_natural_assoc, cancel_epi, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h
  exact h

end HigherFusion
