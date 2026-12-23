/-
The units of the adjunctions between two given 1-morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Units of adjunctions between two given 1-morphisms

Let `c ⊣ e` be an adjunction in a bicategory, with unit `η : 𝟙 a ⟶ c ≫ e`.  Then
`g ↦ η ≫ c ◁ g` is a bijection from the endomorphisms of `e` to the 2-morphisms `𝟙 a ⟶ c ≫ e`,
and it carries exactly the automorphisms of `e` to the units of adjunctions between `c` and `e`.
So the units of these adjunctions are a torsor of the automorphisms of `e`.

* `FusionFieldTheory.bijective_unit_comp_whiskerLeft`: the bijection.
* `FusionFieldTheory.exists_adjunction_unit_comp_whiskerLeft_iff`,
  `FusionFieldTheory.exists_adjunction_unit_eq_iff`: the units.
-/

namespace FusionFieldTheory

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {c : a ⟶ b} {e : b ⟶ a} (adj : c ⊣ e)

/-- The 2-morphism `η ≫ c ◁ g` of an endomorphism `g` is its transpose along the adjunction. -/
theorem unit_comp_whiskerLeft_eq (g : e ⟶ e) :
    adj.unit ≫ c ◁ g = adj.homEquiv₁.symm ((ρ_ e).hom ≫ g) := by
  rw [Adjunction.homEquiv₁_symm_apply]
  bicategory

/-- Composing the unit with an endomorphism of the right adjoint is a bijection. -/
theorem bijective_unit_comp_whiskerLeft :
    Function.Bijective fun g : e ⟶ e => adj.unit ≫ c ◁ g := by
  have h : (fun g : e ⟶ e => adj.unit ≫ c ◁ g) =
      ⇑(((ρ_ e).symm.homCongr (Iso.refl e)).trans adj.homEquiv₁.symm) := by
    funext g
    simp [unit_comp_whiskerLeft_eq]
  rw [h]
  exact Equiv.bijective _

/-- The unit followed by an endomorphism of the right adjoint is the unit of an adjunction exactly
when the endomorphism is invertible. -/
theorem exists_adjunction_unit_comp_whiskerLeft_iff (g : e ⟶ e) :
    (∃ adj' : c ⊣ e, adj'.unit = adj.unit ≫ c ◁ g) ↔ IsIso g := by
  constructor
  · rintro ⟨adj', h⟩
    suffices hg : conjugateEquiv adj adj' (𝟙 c) = g by rw [← hg]; infer_instance
    have hu : adj.homEquiv₁ adj'.unit = (ρ_ e).hom ≫ g := by
      rw [h, unit_comp_whiskerLeft_eq, Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv₁_apply] at hu
    rw [conjugateEquiv_apply', ← cancel_epi (ρ_ e).hom, ← hu]
    bicategory
  · intro hg
    refine ⟨{ unit := adj.unit ≫ c ◁ g, counit := inv g ▷ c ≫ adj.counit,
              left_triangle := ?_, right_triangle := ?_ }, rfl⟩
    · calc
        _ = 𝟙 _ ⊗≫ adj.unit ▷ c ⊗≫ c ◁ ((g ≫ inv g) ▷ c) ⊗≫ c ◁ adj.counit ⊗≫ 𝟙 _ := by
          dsimp only [leftZigzag]; bicategory
        _ = leftZigzag adj.unit adj.counit := by
          rw [IsIso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          dsimp only [leftZigzag]; bicategory
        _ = _ := adj.left_triangle
    · calc
        _ = 𝟙 _ ⊗≫ e ◁ adj.unit ⊗≫ ((e ≫ c) ◁ g ≫ (inv g ▷ c) ▷ e) ⊗≫ adj.counit ▷ e ⊗≫
              𝟙 _ := by
          dsimp only [rightZigzag]; bicategory
        _ = 𝟙 _ ⊗≫ (e ◁ adj.unit ≫ inv g ▷ (c ≫ e)) ⊗≫
              ((e ≫ c) ◁ g ≫ adj.counit ▷ e) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ inv g ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ g ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; dsimp only [rightZigzag]; bicategory
        _ = 𝟙 _ ⊗≫ (inv g ≫ g) ⊗≫ 𝟙 _ := by
          rw [adj.right_triangle]; bicategory
        _ = _ := by
          rw [IsIso.inv_hom_id]; bicategory

/-- The units of adjunctions between `c` and `e` are the images of the automorphisms of `e`, each
of exactly one. -/
theorem exists_adjunction_unit_eq_iff (τ : 𝟙 a ⟶ c ≫ e) :
    (∃ adj' : c ⊣ e, adj'.unit = τ) ↔ ∃! g : e ⟶ e, IsIso g ∧ adj.unit ≫ c ◁ g = τ := by
  obtain ⟨g, rfl⟩ := (bijective_unit_comp_whiskerLeft adj).2 τ
  rw [exists_adjunction_unit_comp_whiskerLeft_iff]
  exact ⟨fun hg => ⟨g, ⟨hg, rfl⟩, fun g' h => (bijective_unit_comp_whiskerLeft adj).1 h.2⟩,
    fun ⟨g', ⟨hg, h⟩, _⟩ => (bijective_unit_comp_whiskerLeft adj).1 h ▸ hg⟩

end FusionFieldTheory
