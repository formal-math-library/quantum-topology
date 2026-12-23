/-
Pullbacks of simplicial sets along maps between products, and the maps of their factors.
-/
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Lifts to a product

A map `f₁ : X₁ ⟶ Y₁` of products `X₁ = X₂ × X₃` and `Y₁ = Y₂ × Y₃` that is the product of `f₂` and
`f₃` is given with its projections. A lift along `f₁` is a lift along `f₂` and one along `f₃`.

## Main results

* `FurtherProofs.SimplicialSpaces.isPullback_of_products`: the lifts along the product are lifts
  along `f₃` over the lifts along `f₂`;
* `FurtherProofs.SimplicialSpaces.fibration_of_products`: the map from the lifts along `f₂` to the
  other factor is a Kan fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace FurtherProofs.SimplicialSpaces

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z P Q : SSet.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}
  {x₂ : X₁ ⟶ X₂} {x₃ : X₁ ⟶ X₃} {y₂ : Y₁ ⟶ Y₂} {y₃ : Y₁ ⟶ Y₃} {g : Z ⟶ Y₁} {p : P ⟶ X₁}
  {z : P ⟶ Z} {q : Q ⟶ X₂} {w : Q ⟶ Z} {r : P ⟶ Q}

/-- A lift to a product splits into a lift to a factor and one to the other factor. -/
theorem isPullback_of_products (h₂ : f₁ ≫ y₂ = x₂ ≫ f₂) (h₃ : f₁ ≫ y₃ = x₃ ≫ f₃)
    (hX : ∀ {T : SSet.{u}} (a : T ⟶ X₂) (b : T ⟶ X₃), ∃ c, c ≫ x₂ = a ∧ c ≫ x₃ = b)
    (hX' : ∀ {T : SSet.{u}} {a b : T ⟶ X₁}, a ≫ x₂ = b ≫ x₂ → a ≫ x₃ = b ≫ x₃ → a = b)
    (hY' : ∀ {T : SSet.{u}} {a b : T ⟶ Y₁}, a ≫ y₂ = b ≫ y₂ → a ≫ y₃ = b ≫ y₃ → a = b)
    (h : IsPullback p z f₁ g) (h' : IsPullback q w f₂ (g ≫ y₂)) (hr : r ≫ q = p ≫ x₂)
    (hr' : r ≫ w = z) : IsPullback r (p ≫ x₃) (w ≫ g ≫ y₃) f₃ := by
  have sq : r ≫ w ≫ g ≫ y₃ = (p ≫ x₃) ≫ f₃ := by
    rw [reassoc_of% hr', ← reassoc_of% h.w, h₃, Category.assoc]
  choose c hc hc' using @hX
  have key : ∀ s : PullbackCone (w ≫ g ≫ y₃) f₃,
      c (s.fst ≫ q) s.snd ≫ f₁ = (s.fst ≫ w) ≫ g := fun s => by
    refine hY' ?_ ?_
    · rw [Category.assoc, h₂, reassoc_of% hc]
      simp only [Category.assoc, h'.w]
    · rw [Category.assoc, h₃, reassoc_of% hc', ← s.condition, Category.assoc, Category.assoc]
  refine ⟨⟨sq⟩, ⟨PullbackCone.IsLimit.mk sq
    (fun s => h.lift (c (s.fst ≫ q) s.snd) (s.fst ≫ w) (key s)) (fun s => ?_) (fun s => ?_)
      fun s m hm hm' => ?_⟩⟩
  · refine h'.hom_ext ?_ ?_
    · rw [Category.assoc, hr, h.lift_fst_assoc, hc]
    · rw [Category.assoc, hr', h.lift_snd]
  · rw [h.lift_fst_assoc, hc']
  · refine h.hom_ext ?_ ?_
    · rw [h.lift_fst]
      refine hX' ?_ ?_
      · rw [hc, Category.assoc, ← hr, reassoc_of% hm]
      · rw [hc', Category.assoc, hm']
    · rw [h.lift_snd, ← hm, Category.assoc, hr']

/-- The map from the lifts to a factor of a Kan fibration to the other factor is a Kan fibration. -/
theorem fibration_of_products [SSet.KanComplex X₂] [Fibration g]
    (hY : ∀ {T : SSet.{u}} (a : T ⟶ Y₂) (b : T ⟶ Y₃), ∃ c, c ≫ y₂ = a ∧ c ≫ y₃ = b)
    (hY' : ∀ {T : SSet.{u}} {a b : T ⟶ Y₁}, a ≫ y₂ = b ≫ y₂ → a ≫ y₃ = b ≫ y₃ → a = b)
    (h' : IsPullback q w f₂ (g ≫ y₂)) : Fibration (w ≫ g ≫ y₃) := by
  obtain ⟨c, hc, hc'⟩ := hY (fst X₂ Y₃ ≫ f₂) (snd X₂ Y₃)
  have sq : w ≫ g = CartesianMonoidalCategory.lift q (w ≫ g ≫ y₃) ≫ c := by
    refine hY' ?_ ?_
    · rw [Category.assoc, Category.assoc, hc, CartesianMonoidalCategory.lift_fst_assoc, h'.w]
    · rw [Category.assoc, Category.assoc, hc', CartesianMonoidalCategory.lift_snd]
  have key : ∀ s : PullbackCone g c, (s.snd ≫ fst X₂ Y₃) ≫ f₂ = s.fst ≫ g ≫ y₂ := fun s => by
    rw [reassoc_of% s.condition, hc, Category.assoc]
  have hp : IsPullback w (CartesianMonoidalCategory.lift q (w ≫ g ≫ y₃)) g c :=
    ⟨⟨sq⟩, ⟨PullbackCone.IsLimit.mk sq (fun s => h'.lift (s.snd ≫ fst X₂ Y₃) s.fst (key s))
      (fun s => h'.lift_snd _ _ _) (fun s => by
        ext : 1
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, h'.lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, h'.lift_snd_assoc,
            reassoc_of% s.condition, hc']) fun s m hm hm' => by
        refine h'.hom_ext ?_ ?_
        · rw [h'.lift_fst, ← hm', Category.assoc, CartesianMonoidalCategory.lift_fst]
        · rw [h'.lift_snd, hm]⟩⟩
  have := fibration_of_isPullback hp
  have := fibration_snd X₂ Y₃
  rw [← CartesianMonoidalCategory.lift_snd q (w ≫ g ≫ y₃)]
  infer_instance

end FurtherProofs.SimplicialSpaces
