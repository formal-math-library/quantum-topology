import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Support

/-!
# The component of an object of a finite semisimple 2-category

For an object `a` of a finite semisimple 2-category, every object has an idempotent 2-morphism of
its identity that cuts out the part connected with `a` by 1-morphisms.  These idempotents form a
natural family.

* `exists_component`: the idempotent with its properties.
* `component_natural`: naturality.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- **The idempotent of an object that cuts out the component of `a`**: it fixes the 1-morphisms
from and to `a` and kills what they do not see. -/
theorem exists_component (hB : IsFiniteSemisimpleTwoCategory B k) (a x : B) :
    ∃ θ : 𝟙 x ⟶ 𝟙 x, (∀ f : a ⟶ x, f ◁ θ = 𝟙 _) ∧ (∀ g : x ⟶ a, θ ▷ g = 𝟙 _) ∧
      (∀ {y : B} {p q : x ⟶ y} (β : p ⟶ q), (∀ f : a ⟶ x, f ◁ β = 0) → θ ▷ p ≫ 𝟙 x ◁ β = 0) ∧
      ∀ {y : B} {p q : y ⟶ x} (β : p ⟶ q), (∀ g : x ⟶ a, β ▷ g = 0) → β ▷ 𝟙 x ≫ q ◁ θ = 0 := by
  obtain ⟨F, G, S, R, h⟩ := exists_support hB x a
  refine ⟨S ≫ R, fun f => whiskerLeft_eq_id h f (hB.hasAdjoints f).1, h, fun {y p q} β hβ => ?_,
    fun {y p q} β hβ => ?_⟩
  · let L := AddMonoidHom.mk' (fun t : G ≫ p ⟶ G ≫ q => F ◁ t)
      fun _ _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
    have h₀ : F ◁ G ◁ β = 0 := (congrArg L (hβ G)).trans (map_zero L)
    rw [comp_whiskerRight, Category.assoc, ← whisker_exchange, comp_whiskerLeft, h₀, zero_comp,
      comp_zero, zero_comp, comp_zero]
  · let L := AddMonoidHom.mk' (fun t : p ≫ F ⟶ q ≫ F => t ▷ G)
      fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
    have h₀ : β ▷ F ▷ G = 0 := (congrArg L (hβ F)).trans (map_zero L)
    rw [whiskerLeft_comp, ← whisker_exchange_assoc, whiskerRight_comp, h₀, zero_comp, comp_zero,
      zero_comp, comp_zero]

/-- The idempotents that cut out the component of `a` form a natural family. -/
theorem component_natural (hB : IsFiniteSemisimpleTwoCategory B k) (a : B) {x x' : B} (f : x ⟶ x') :
    (λ_ f).inv ≫ (exists_component hB a x).choose ▷ f ≫ (λ_ f).hom =
      (ρ_ f).inv ≫ f ◁ (exists_component hB a x').choose ≫ (ρ_ f).hom := by
  obtain ⟨-, h₁, h₂, -⟩ := (exists_component hB a x).choose_spec
  obtain ⟨h₃, -, -, h₄⟩ := (exists_component hB a x').choose_spec
  set θ := (exists_component hB a x).choose
  set θ' := (exists_component hB a x').choose
  have hL : (λ_ f).inv ≫ θ ▷ f ≫ (λ_ f).hom ≫ (𝟙 f - (ρ_ f).inv ≫ f ◁ θ' ≫ (ρ_ f).hom) = 0 := by
    have h := h₂ (𝟙 f - (ρ_ f).inv ≫ f ◁ θ' ≫ (ρ_ f).hom) fun g => ?_
    · rw [← leftUnitor_naturality, reassoc_of% h, zero_comp, comp_zero]
    · have hg : g ◁ f ◁ θ' = 𝟙 _ := by
        rw [← cancel_mono (α_ g f (𝟙 x')).inv, ← cancel_epi (α_ g f (𝟙 x')).hom,
          ← comp_whiskerLeft, h₃]
        simp
      let L := AddMonoidHom.mk' (fun t : f ⟶ f => g ◁ t)
        fun _ _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
      refine (map_sub L _ _).trans (sub_eq_zero.2 ?_)
      simp [L, hg]
  have hR : (𝟙 f - (λ_ f).inv ≫ θ ▷ f ≫ (λ_ f).hom) ≫ (ρ_ f).inv ≫ f ◁ θ' ≫ (ρ_ f).hom = 0 := by
    have h := h₄ (𝟙 f - (λ_ f).inv ≫ θ ▷ f ≫ (λ_ f).hom) fun g => ?_
    · rw [rightUnitor_inv_naturality_assoc, reassoc_of% h, zero_comp, comp_zero]
    · have hg : θ ▷ f ▷ g = 𝟙 _ := by
        rw [← cancel_mono (α_ (𝟙 x) f g).hom, ← cancel_epi (α_ (𝟙 x) f g).inv,
          ← whiskerRight_comp, h₁]
        simp
      let R := AddMonoidHom.mk' (fun t : f ⟶ f => t ▷ g)
        fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
      refine (map_sub R _ _).trans (sub_eq_zero.2 ?_)
      simp [R, hg]
  rw [Preadditive.comp_sub, Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_zero] at hL
  rw [Preadditive.sub_comp, sub_eq_zero] at hR
  simp only [Category.comp_id, Category.id_comp, Category.assoc] at hL hR
  exact hL.trans hR.symm

end FurtherProofs.MultifusionClassification
