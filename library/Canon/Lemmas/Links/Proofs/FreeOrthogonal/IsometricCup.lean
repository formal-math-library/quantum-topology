import Canon.Lemmas.SharedLemmasB.ConjugateLinearDaggers
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Converse
import Canon.Published.FreeOrthogonal.IsometricCup
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Isometric cups, defined twice

An isometric cup is an isometry `s : 𝟙 ⟶ X ⊗ X` of a dagger monoidal category over the complex
numbers whose snake `(s† ⊗ 1) ∘ (1 ⊗ s)` is a constant. `FreeOrth.HasSnake` and
`Published.FreeOrthogonal.IsIsometricCup` both state this, the first with a complex and the second
with a real constant. The daggers are translated by `SharedLemmasB.daggerEquiv`.

## Main results

* `Published.Links.IsometricCup.hasSnake_ofReal_iff`: for real constants the two notions agree.
* `Published.Links.IsometricCup.hasSnake_iff`: in a dagger monoidal category the constant of
  `FreeOrth.HasSnake` is always real, unless all morphisms are zero, so that the two notions agree
  for all constants.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.Links.IsometricCup

section Snake

variable {C : Type u} [Category.{v} C]

theorem dagger_hom [DaggerCategory C] {X Y : C} (e : X ≅ Y) [h : IsUnitary e.hom] :
    e.hom† = e.inv :=
  (Iso.hom_comp_eq_id e).1 h.hom_dagger_id

theorem dagger_inv [DaggerCategory C] {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] :
    e.inv† = e.hom := by
  rw [← dagger_hom, DaggerCategory.dagger_dagger]

variable [MonoidalCategory C] {X : C}

/-- The adjoint of the snake of `s` is the snake on the other side. -/
theorem dagger_snake [DaggerCategory C] [IsDaggerMonoidal C] (s : 𝟙_ C ⟶ X ⊗ X) :
    ((ρ_ X).inv ≫ X ◁ s ≫ (α_ X X X).inv ≫ s† ▷ X ≫ (λ_ X).hom)† =
      (λ_ X).inv ≫ s ▷ X ≫ (α_ X X X).hom ≫ X ◁ s† ≫ (ρ_ X).hom := by
  simp only [DaggerCategory.dagger_comp, dagger_hom, dagger_inv, ← tensorHom_id, ← id_tensorHom,
    IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id, DaggerCategory.dagger_dagger,
    Category.assoc]

/-- A cup between two caps: the left snake followed by the right cap is the right snake followed by
the left cap. -/
theorem snake_whiskerRight_comp (s : 𝟙_ C ⟶ X ⊗ X) (u : X ⊗ X ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ s ≫ (α_ X X X).inv ≫ u ▷ X ≫ (λ_ X).hom) ▷ X ≫ u =
      X ◁ ((λ_ X).inv ≫ s ▷ X ≫ (α_ X X X).hom ≫ X ◁ u ≫ (ρ_ X).hom) ≫ u := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ s ▷ X ⊗≫ (u ▷ (X ⊗ X) ≫ 𝟙_ C ◁ u) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s ▷ X ⊗≫ ((X ⊗ X) ◁ u ≫ u ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

end Snake

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [D : TensorCat.DaggerCategory C] {X : C} {s : 𝟙_ C ⟶ X ⊗ X}

/-- For a real constant `FreeOrth.HasSnake` and `Published.FreeOrthogonal.IsIsometricCup` agree. -/
theorem hasSnake_ofReal_iff (β : ℝ) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    FreeOrth.HasSnake X s β ↔ Published.FreeOrthogonal.IsIsometricCup s β := by
  let _ := (SharedLemmasB.daggerEquiv C D).1
  have h (f : X ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ X) : (ρ_ X).inv ≫ f ≫ (λ_ X).hom = (β : ℂ) • 𝟙 X ↔
      f = (β : ℂ) • ((ρ_ X).hom ≫ (λ_ X).inv) := by
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv, Linear.comp_smul, Linear.smul_comp, Category.comp_id]
  have h' := h (X ◁ s ≫ (α_ X X X).inv ≫ D.dagger s ▷ X)
  simp only [Category.assoc] at h'
  exact ⟨fun hs => ⟨hs.isometry, h'.1 hs.snake_eq⟩, fun hs => ⟨hs.comp_dagger, h'.2 hs.snake⟩⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The constant of `FreeOrth.HasSnake` is real in a dagger monoidal category with a nonzero
unit. -/
theorem conj_eq_of_hasSnake (hD : letI := (SharedLemmasB.daggerEquiv C D).1; IsDaggerMonoidal C)
    (h₀ : 𝟙 (𝟙_ C) ≠ 0) {β : ℂ} (h : FreeOrth.HasSnake X s β) : starRingEnd ℂ β = β := by
  let _ := (SharedLemmasB.daggerEquiv C D).1
  have h₁ : (ρ_ X).inv ≫ X ◁ s ≫ (α_ X X X).inv ≫ s† ▷ X ≫ (λ_ X).hom = β • 𝟙 X := h.snake_eq
  have h₂ : (β • 𝟙 X)† = starRingEnd ℂ β • 𝟙 X :=
    (map_smulₛₗ D.dagger β (𝟙 X)).trans (congrArg _ (DaggerCategory.dagger_id X))
  have h₃ := congrArg (s ≫ ·) (snake_whiskerRight_comp s s†)
  rw [← dagger_snake, h₁, h₂, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, show s ≫ s† = 𝟙 _ from h.isometry] at h₃
  exact (smul_left_injective ℂ h₀ h₃).symm

omit [Linear ℂ C] D [MonoidalLinear ℂ C] in
/-- If the identity of the unit object is zero, so are all morphisms. -/
theorem hom_eq_zero (h₀ : 𝟙 (𝟙_ C) = 0) {Y Z : C} (f : Y ⟶ Z) : f = 0 := by
  have h : 𝟙 Y = 0 := by
    rw [← (λ_ Y).inv_hom_id, ← Category.id_comp (λ_ Y).hom, ← id_whiskerRight, h₀,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [← Category.id_comp f, h, Limits.zero_comp]

/-- **Isometric cups.** In a dagger monoidal category, `FreeOrth.HasSnake` for a complex constant
`β` says that `Published.FreeOrthogonal.IsIsometricCup` holds with the real part of `β` and that `β`
is a real number, unless all morphisms of the category are zero. -/
theorem hasSnake_iff (hD : letI := (SharedLemmasB.daggerEquiv C D).1; IsDaggerMonoidal C) (β : ℂ) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    FreeOrth.HasSnake X s β ↔
      Published.FreeOrthogonal.IsIsometricCup s β.re ∧ ((β.re : ℂ) = β ∨ 𝟙 (𝟙_ C) = 0) := by
  let _ := (SharedLemmasB.daggerEquiv C D).1
  by_cases h₀ : 𝟙 (𝟙_ C) = 0
  · have h {Y Z : C} (f g : Y ⟶ Z) : f = g := (hom_eq_zero h₀ f).trans (hom_eq_zero h₀ g).symm
    exact ⟨fun _ => ⟨⟨h _ _, h _ _⟩, .inr h₀⟩, fun _ => ⟨h _ _, h _ _⟩⟩
  · rw [or_iff_left h₀, ← hasSnake_ofReal_iff]
    constructor
    · intro h
      have hb := Complex.conj_eq_iff_re.1 (conj_eq_of_hasSnake hD h₀ h)
      exact ⟨hb.symm ▸ h, hb⟩
    · rintro ⟨h, hb⟩
      exact hb ▸ h

end Published.Links.IsometricCup
