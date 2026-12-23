/-
The Gray category of a realisation is linear.
-/
import Canon.Lemmas.FurtherTheory.Gray.RealisationLaws

/-!
# Linearity of a realisation

The operations of a realisation are bilinear and its bijections on 3-morphisms are linear, so all
compositions of 3-morphisms of its Gray category are linear.

## Main results

* `FurtherTheory.GrayRealisation.isLinear`: the Gray category of a realisation is linear.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayRealisation

/-- A map into the 2-cells between two 1-cells is linear if it is a linear map up to equalities of
the ends. -/
theorem isLinearMap_of_heq {k : Type uk} [Field k] {B : Type u₀} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {M : Type*} [AddCommGroup M]
    [Module k M] {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : HEq f f') (hg : HEq g g') (L : M →ₗ[k] (f ⟶ g)) (F : M → (f' ⟶ g'))
    (h : ∀ m, HEq (L m) (F m)) : IsLinearMap k F := by
  subst hx hy
  cases hf
  cases hg
  obtain rfl : F = L := funext fun m => (eq_of_heq (h m)).symm
  exact L.isLinear

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)

/-- The Gray category of a realisation is linear: its whiskerings and its compositions with a
1-morphism act linearly on 3-morphisms. -/
theorem isLinear : R.G.IsLinear k where
  whiskerLeft {a b f g h} X Y Y' := by
    obtain ⟨a, rfl⟩ := R.e₀.surjective a
    obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨f, rfl⟩ := R.e₁.surjective f
    obtain ⟨g, rfl⟩ := R.e₁.surjective g
    obtain ⟨h, rfl⟩ := R.e₁.surjective h
    obtain ⟨X, rfl⟩ := R.e₂.surjective X
    obtain ⟨Y, rfl⟩ := R.e₂.surjective Y
    obtain ⟨Y', rfl⟩ := R.e₂.surjective Y'
    refine isLinearMap_of_heq rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X Y'))
      (R.e₃.toLinearMap ∘ₗ O.hcomp₃ (O.id₃ X) ∘ₗ R.e₃.symm.toLinearMap) _ fun φ => ?_
    have := R.map_hcomp₃ (O.id₃ X) (R.e₃.symm φ)
    simpa [R.map_id₃] using this
  whiskerRight {a b f g h} X X' Y := by
    obtain ⟨a, rfl⟩ := R.e₀.surjective a
    obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨f, rfl⟩ := R.e₁.surjective f
    obtain ⟨g, rfl⟩ := R.e₁.surjective g
    obtain ⟨h, rfl⟩ := R.e₁.surjective h
    obtain ⟨X, rfl⟩ := R.e₂.surjective X
    obtain ⟨X', rfl⟩ := R.e₂.surjective X'
    obtain ⟨Y, rfl⟩ := R.e₂.surjective Y
    refine isLinearMap_of_heq rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X' Y))
      (R.e₃.toLinearMap ∘ₗ O.hcomp₃.flip (O.id₃ Y) ∘ₗ R.e₃.symm.toLinearMap) _ fun φ => ?_
    have := R.map_hcomp₃ (R.e₃.symm φ) (O.id₃ Y)
    simpa [R.map_id₃] using this
  compLeft {a b} c f := by
    obtain ⟨a, rfl⟩ := R.e₀.surjective a
    obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨c, rfl⟩ := R.e₀.surjective c
    obtain ⟨f, rfl⟩ := R.e₁.surjective f
    have key : ∀ {g g' : R.G.Hom (R.e₀ b) (R.e₀ c)} (Y Y' : g ⟶ g'), IsLinearMap k fun ψ : Y ⟶ Y' =>
        (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂
          (𝟙 (𝟙 (R.e₁ f)) ×ₘ ψ : (𝟙 (R.e₁ f) ×ₘ Y) ⟶ (𝟙 (R.e₁ f) ×ₘ Y')) := by
      intro g g' Y Y'
      obtain ⟨g, rfl⟩ := R.e₁.surjective g
      obtain ⟨g', rfl⟩ := R.e₁.surjective g'
      obtain ⟨Y, rfl⟩ := R.e₂.surjective Y
      obtain ⟨Y', rfl⟩ := R.e₂.surjective Y'
      refine isLinearMap_of_heq (R.map_comp₁ f g) (R.map_comp₁ f g') (mapLeft R f Y)
        (mapLeft R f Y')
        (R.e₃.toLinearMap ∘ₗ O.box₃ (O.id₃ (O.id₂ f)) ∘ₗ R.e₃.symm.toLinearMap) _ fun ψ => ?_
      have := mapLeft₃ R f (R.e₃.symm ψ)
      simpa using this
    exact ⟨fun η θ => (key _ _).map_add η θ, fun r η => (key _ _).map_smul r η⟩
  compRight a {b c} g := by
    obtain ⟨a, rfl⟩ := R.e₀.surjective a
    obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨c, rfl⟩ := R.e₀.surjective c
    obtain ⟨g, rfl⟩ := R.e₁.surjective g
    have key : ∀ {f f' : R.G.Hom (R.e₀ a) (R.e₀ b)} (X X' : f ⟶ f'), IsLinearMap k fun φ : X ⟶ X' =>
        (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂
          (φ ×ₘ 𝟙 (𝟙 (R.e₁ g)) : (X ×ₘ 𝟙 (R.e₁ g)) ⟶ (X' ×ₘ 𝟙 (R.e₁ g))) := by
      intro f f' X X'
      obtain ⟨f, rfl⟩ := R.e₁.surjective f
      obtain ⟨f', rfl⟩ := R.e₁.surjective f'
      obtain ⟨X, rfl⟩ := R.e₂.surjective X
      obtain ⟨X', rfl⟩ := R.e₂.surjective X'
      refine isLinearMap_of_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (mapRight R X g)
        (mapRight R X' g)
        (R.e₃.toLinearMap ∘ₗ O.box₃.flip (O.id₃ (O.id₂ g)) ∘ₗ R.e₃.symm.toLinearMap) _ fun φ => ?_
      have := mapRight₃ R (R.e₃.symm φ) g
      simpa using this
    exact ⟨fun η θ => (key _ _).map_add η θ, fun r η => (key _ _).map_smul r η⟩

end FurtherTheory.GrayRealisation
