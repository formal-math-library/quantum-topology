import Canon.CategoryTheory.Bicategory.Linear.Basic

/-!
# Linear bicategories by horizontal composition

## Main results

* `CategoryTheory.Bicategory.locallyLinear_iff_horizontal`: a bicategory is linear if and only if
  horizontal composition is bilinear.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- **Linear bicategories.**  Let the 2-morphisms between two 1-morphisms form vector spaces such
that vertical composition is bilinear.  The bicategory is locally linear if and only if horizontal
composition is bilinear too and these vector spaces are finite-dimensional. -/
theorem locallyLinear_iff_horizontal : LocallyLinear k B ↔
    (∀ {a b : B} (f g : a ⟶ b), Module.Finite k (f ⟶ g)) ∧
    ∀ {a b c : B} (f g : a ⟶ b) (h i : b ⟶ c),
      ∃ T : (f ⟶ g) →ₗ[k] (h ⟶ i) →ₗ[k] (f ≫ h ⟶ g ≫ i), ∀ η θ, T η θ = η ▷ h ≫ g ◁ θ := by
  constructor
  · intro H
    refine ⟨fun f g => (H.homFinite _ _).1 f g, fun f g h i =>
      ⟨LinearMap.mk₂ k (fun η θ => η ▷ h ≫ g ◁ θ) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩⟩
    · intro η η' θ
      rw [H.add_whiskerRight, Preadditive.add_comp]
    · intro r η θ
      rw [H.smul_whiskerRight, Linear.smul_comp]
    · intro η θ θ'
      rw [H.whiskerLeft_add, Preadditive.comp_add]
    · intro r η θ
      rw [H.whiskerLeft_smul, Linear.comp_smul]
  · rintro ⟨hfin, H⟩
    have hl {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
        ∃ T : (g ⟶ h) →ₗ[k] (f ≫ g ⟶ f ≫ h), ∀ η, T η = f ◁ η := by
      obtain ⟨T, hT⟩ := H f f g h
      exact ⟨T (𝟙 f), fun η => by simp [hT]⟩
    have hr {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
        ∃ T : (f ⟶ g) →ₗ[k] (f ≫ h ⟶ g ≫ h), ∀ η, T η = η ▷ h := by
      obtain ⟨T, hT⟩ := H f g h h
      exact ⟨T.flip (𝟙 h), fun η => by simp [hT]⟩
    refine ⟨fun a b => ⟨fun f g => hfin f g⟩, ?_, ?_, ?_, ?_⟩
    · intro a b c f g h η θ
      obtain ⟨T, hT⟩ := hl f g h
      simp only [← hT, map_add]
    · intro a b c f g h r η
      obtain ⟨T, hT⟩ := hl f g h
      simp only [← hT, map_smul]
    · intro a b c f g η θ h
      obtain ⟨T, hT⟩ := hr f g h
      simp only [← hT, map_add]
    · intro a b c f g r η h
      obtain ⟨T, hT⟩ := hr f g h
      simp only [← hT, map_smul]

end CategoryTheory.Bicategory
