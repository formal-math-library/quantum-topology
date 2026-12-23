import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Cocartesian transport along one morphism of the base

For a functor `p : D ⥤ I` and a class `W` of vertical morphisms, transport of `W` along a morphism
of the base is stable under composition, and it may be checked on chosen lifts.

## Main definitions and results

* `InfinityCat.RelativeLocalization.TransportsAlong p W f`.
* `InfinityCat.RelativeLocalization.TransportsAlong.comp`, `transportsAlong_of_lifts`.
-/

open CategoryTheory Functor

namespace InfinityCat.RelativeLocalization

variable {D I : Type*} [Category D] [Category I] (p : D ⥤ I) (W : MorphismProperty D)

/-- Cocartesian transport along `f` keeps the class `W`. -/
def TransportsAlong {i j : I} (f : i ⟶ j) : Prop :=
  ∀ ⦃a a' b b' : D⦄ (φ : a ⟶ a') (φ' : b ⟶ b') (w : a ⟶ b) (w' : a' ⟶ b'),
    p.IsStronglyCocartesian f φ → p.IsStronglyCocartesian f φ' →
      p.IsHomLift (𝟙 j) w' → φ ≫ w' = w ≫ φ' → W w → W w'

variable {p W} (hvert : ∀ ⦃a b : D⦄ (f : a ⟶ b), W f → p.IsHomLift (𝟙 (p.obj a)) f)
include hvert

/-- A member of the class followed by a lift lies over the same morphism. -/
theorem isHomLift_comp_lift {a b b' : D} {i j : I} {f : i ⟶ j} {w : a ⟶ b} (hw : W w)
    (ha : p.obj a = i) (φ' : b ⟶ b') [p.IsHomLift f φ'] : p.IsHomLift f (w ≫ φ') := by
  subst ha
  have := hvert w hw
  infer_instance

/-- **Transports compose.** -/
theorem TransportsAlong.comp {i j l : I} {f : i ⟶ j} {g : j ⟶ l}
    (hlift : ∀ a : D, p.obj a = i → ∃ (b : D) (φ : a ⟶ b), p.IsStronglyCocartesian f φ)
    (hf : TransportsAlong p W f) (hg : TransportsAlong p W g) :
    TransportsAlong p W (f ≫ g) := by
  intro a a' b b' φ φ' w w' hφ hφ' hw' e hw
  obtain ⟨a₁, φ₁, h₁⟩ := hlift a (IsHomLift.domain_eq p (f ≫ g) φ)
  obtain ⟨b₁, φ₁', h₁'⟩ := hlift b (IsHomLift.domain_eq p (f ≫ g) φ')
  have hfac : φ₁ ≫ IsStronglyCocartesian.map p f φ₁ (g := g) rfl φ = φ :=
    IsStronglyCocartesian.fac ..
  have hfac' : φ₁' ≫ IsStronglyCocartesian.map p f φ₁' (g := g) rfl φ' = φ' :=
    IsStronglyCocartesian.fac ..
  have hmid := isHomLift_comp_lift hvert hw (IsHomLift.domain_eq p (f ≫ g) φ) φ₁' (f := f)
  let w₁ := IsStronglyCocartesian.map p f φ₁ (g := 𝟙 j) (Category.comp_id f).symm (w ≫ φ₁')
  let χ := IsStronglyCocartesian.map p f φ₁ (g := g) rfl φ
  let χ' := IsStronglyCocartesian.map p f φ₁' (g := g) rfl φ'
  have hw₁ : φ₁ ≫ w₁ = w ≫ φ₁' := IsStronglyCocartesian.fac ..
  have hχ : p.IsStronglyCocartesian g χ := by
    have : p.IsStronglyCocartesian (f ≫ g) (φ₁ ≫ χ) := hfac.symm ▸ hφ
    exact IsStronglyCocartesian.of_comp (f := f) (φ := φ₁) p
  have hχ' : p.IsStronglyCocartesian g χ' := by
    have : p.IsStronglyCocartesian (f ≫ g) (φ₁' ≫ χ') := hfac'.symm ▸ hφ'
    exact IsStronglyCocartesian.of_comp (f := f) (φ := φ₁') p
  refine hg χ χ' w₁ w' hχ hχ' hw' ?_ (hf φ₁ φ₁' w w₁ h₁ h₁' inferInstance hw₁ hw)
  refine IsStronglyCocartesian.ext p f φ₁ g ?_
  rw [← Category.assoc, hfac, e, ← Category.assoc, hw₁, Category.assoc, hfac']

/-- **Transport may be checked on chosen lifts**: any two lifts at one object differ by a vertical
isomorphism. -/
theorem transportsAlong_of_lifts
    (hiso : ∀ ⦃a b : D⦄ (f : a ⟶ b) [IsIso f], p.IsHomLift (𝟙 (p.obj a)) f → W f)
    (hcomp : ∀ ⦃a b d : D⦄ (f : a ⟶ b) (g : b ⟶ d), W f → W g → W (f ≫ g))
    {i j : I} {f : i ⟶ j} (P : ∀ ⦃a a' : D⦄, (a ⟶ a') → Prop)
    (hex : ∀ a : D, p.obj a = i → ∃ (a' : D) (φ : a ⟶ a'), P φ ∧ p.IsStronglyCocartesian f φ)
    (h : ∀ ⦃a a' b b' : D⦄ (φ : a ⟶ a') (φ' : b ⟶ b') (w : a ⟶ b) (w' : a' ⟶ b'),
      P φ → P φ' → p.IsStronglyCocartesian f φ → p.IsStronglyCocartesian f φ' →
        p.IsHomLift (𝟙 j) w' → φ ≫ w' = w ≫ φ' → W w → W w') :
    TransportsAlong p W f := by
  intro a a' b b' φ φ' w w' hφ hφ' hw' e hw
  obtain ⟨a₀, φ₀, hP, h₀⟩ := hex a (IsHomLift.domain_eq p f φ)
  obtain ⟨b₀, φ₀', hP', h₀'⟩ := hex b (IsHomLift.domain_eq p f φ')
  let u : a' ≅ a₀ := IsCocartesian.codomainUniqueUpToIso p f φ φ₀
  let v : b₀ ≅ b' := IsCocartesian.codomainUniqueUpToIso p f φ₀' φ'
  have hu : p.IsHomLift (𝟙 j) u.hom := IsCocartesian.map_isHomLift p f φ φ₀
  have hv : p.IsHomLift (𝟙 j) v.hom := IsCocartesian.map_isHomLift p f φ₀' φ'
  have hu₀ : φ ≫ u.hom = φ₀ := IsCocartesian.fac p f φ φ₀
  have hv₀ : φ₀' ≫ v.hom = φ' := IsCocartesian.fac p f φ₀' φ'
  have := isHomLift_comp_lift hvert hw (IsHomLift.domain_eq p f φ) φ₀' (f := f)
  let w₀ : a₀ ⟶ b₀ := IsCocartesian.map p f φ₀ (w ≫ φ₀')
  have hw₀ : φ₀ ≫ w₀ = w ≫ φ₀' := IsCocartesian.fac p f φ₀ _
  have hW : W (u.hom ≫ w₀ ≫ v.hom) := by
    refine hcomp _ _ (hiso _ ?_) (hcomp _ _ (h φ₀ φ₀' w w₀ hP hP' h₀ h₀' inferInstance hw₀ hw)
      (hiso _ ?_))
    · rwa [IsHomLift.codomain_eq p f φ]
    · rwa [IsHomLift.codomain_eq p f φ₀']
  suffices w' = u.hom ≫ w₀ ≫ v.hom by rwa [this]
  refine IsCocartesian.ext p f φ _ _ ?_
  rw [e, ← Category.assoc, hu₀, ← Category.assoc, hw₀, Category.assoc, hv₀]

end InfinityCat.RelativeLocalization
