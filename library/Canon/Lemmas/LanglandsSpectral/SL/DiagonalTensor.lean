import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.LanglandsSpectral.SL.Extendable

/-!
# Universal arrows tensored along a diagonal

Let `p : S ⥤ A` be pullback from a base, `pr₁`, `pr₂ : A ⥤ B` pullbacks along the two projections
of the square of the space over the base and `D : B ⥤ A` restriction to the diagonal, all strong
monoidal.  By base change and the projection formula the exterior product of two universal
arrows is universal; where restriction to the diagonal is bijective on maps to pullbacks from
the base, so is their tensor product.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_exterior`: exterior products of universal arrows.
* `LanglandsSpectral.isUniversalArrowTo_tensorHom_of_bijective`: their tensor products.
-/

namespace LanglandsSpectral

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor

variable {S A B : Type*} [Category* S] [Category* A] [Category* B] [MonoidalCategory S]
  [MonoidalCategory A] [MonoidalCategory B] {p : S ⥤ A} {pr₁ pr₂ : A ⥤ B} [p.Monoidal]
  [pr₁.Monoidal] (e : p ⋙ pr₂ ≅ p ⋙ pr₁)

/-- The arrow of the exterior product of two arrows to pullbacks from the base. -/
def exteriorArrow {F G : A} {R R' : S} (η : F ⟶ p.obj R) (θ : G ⟶ p.obj R') :
    pr₁.obj F ⊗ pr₂.obj G ⟶ pr₁.obj (p.obj (R ⊗ R')) :=
  (pr₁.map η ⊗ₘ (pr₂.map θ ≫ e.hom.app R')) ≫ μ pr₁ _ _ ≫ pr₁.map (μ p R R')

/-- **The exterior product of universal arrows is universal**, given the projection formula
and base change. -/
theorem isUniversalArrowTo_exterior
    (hp : ∀ {H : A} {R : S} (η : H ⟶ p.obj R), p.IsUniversalArrowTo η → ∀ X : S,
      p.IsUniversalArrowTo (η ▷ p.obj X ≫ μ p R X))
    (hpr : ∀ {H : B} {R : A} (v : H ⟶ pr₁.obj R), pr₁.IsUniversalArrowTo v → ∀ X : A,
      pr₁.IsUniversalArrowTo (pr₁.obj X ◁ v ≫ μ pr₁ X R))
    {F G : A} {R R' : S} {η : F ⟶ p.obj R} (hη : p.IsUniversalArrowTo η) {θ : G ⟶ p.obj R'}
    (hθ : pr₁.IsUniversalArrowTo (pr₂.map θ ≫ e.hom.app R')) :
    (p ⋙ pr₁).IsUniversalArrowTo (exteriorArrow e η θ) := by
  have h := (IsUniversalArrowTo.comp_iff (hpr _ hθ F) (η ▷ p.obj R' ≫ μ p R R')).2 (hp η hη R')
  refine (congrArg (p ⋙ pr₁).IsUniversalArrowTo ?_).mp h
  simp only [exteriorArrow, Functor.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc, whisker_exchange_assoc, tensorHom_def_assoc]

variable {D : B ⥤ A} [D.Monoidal] (γ₁ : pr₁ ⋙ D ≅ 𝟭 A) (γ₂ : pr₂ ⋙ D ≅ 𝟭 A)
  [NatTrans.IsMonoidal γ₁.hom]

/-- On the diagonal the exterior product of arrows is their tensor product. -/
theorem map_exteriorArrow
    (he : ∀ X, D.map (e.hom.app X) ≫ γ₁.hom.app (p.obj X) = γ₂.hom.app (p.obj X))
    {F G : A} {R R' : S} (η : F ⟶ p.obj R) (θ : G ⟶ p.obj R') :
    D.map (exteriorArrow e η θ) ≫ γ₁.hom.app (p.obj (R ⊗ R')) =
      δ D (pr₁.obj F) (pr₂.obj G) ≫ (γ₁.hom.app F ⊗ₘ γ₂.hom.app G) ≫ (η ⊗ₘ θ) ≫ μ p R R' := by
  have hm : D.map (μ pr₁ (p.obj R) (p.obj R')) ≫ γ₁.hom.app (p.obj R ⊗ p.obj R') =
      δ D (pr₁.obj (p.obj R)) (pr₁.obj (p.obj R')) ≫
        (γ₁.hom.app (p.obj R) ⊗ₘ γ₁.hom.app (p.obj R')) := by
    have hg := NatTrans.IsMonoidal.tensor (τ := γ₁.hom) (p.obj R) (p.obj R')
    simp only [Functor.LaxMonoidal.comp_μ] at hg
    dsimp at hg
    simp only [Category.comp_id, Category.assoc] at hg
    rw [← hg, Functor.Monoidal.δ_μ_assoc]
  have hn := γ₁.hom.naturality (μ p R R')
  have h₁ := γ₁.hom.naturality η
  have h₂ := γ₂.hom.naturality θ
  dsimp at hn h₁ h₂
  simp only [exteriorArrow, Functor.map_comp, Category.assoc]
  dsimp
  rw [hn, reassoc_of% hm, ← δ_natural_assoc, Functor.map_comp,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, he, h₁, h₂,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- **The tensor product of universal arrows is universal** when the exterior product is and
restriction to the diagonal is bijective on maps from the exterior product to pullbacks from the
base. -/
theorem isUniversalArrowTo_tensorHom_of_bijective
    (he : ∀ X, D.map (e.hom.app X) ≫ γ₁.hom.app (p.obj X) = γ₂.hom.app (p.obj X))
    {F G : A} {R R' : S} {η : F ⟶ p.obj R} {θ : G ⟶ p.obj R'}
    (hw : (p ⋙ pr₁).IsUniversalArrowTo (exteriorArrow e η θ))
    (hD : ∀ X, Function.Bijective
      (D.map : (pr₁.obj F ⊗ pr₂.obj G ⟶ pr₁.obj (p.obj X)) → _)) :
    p.IsUniversalArrowTo ((η ⊗ₘ θ) ≫ μ p R R') := by
  have h := map_exteriorArrow e γ₁ γ₂ he η θ
  rw [← Category.assoc (δ D _ _)] at h
  rw [← IsUniversalArrowTo.precomp_iff (δ D (pr₁.obj F) (pr₂.obj G) ≫
    (γ₁.hom.app F ⊗ₘ γ₂.hom.app G)), ← h]
  intro W
  have hk : (fun φ : R ⊗ R' ⟶ W => (D.map (exteriorArrow e η θ) ≫
      γ₁.hom.app (p.obj (R ⊗ R'))) ≫ p.map φ) =
      (fun ψ => ψ ≫ γ₁.hom.app (p.obj W)) ∘ D.map ∘
        fun φ => exteriorArrow e η θ ≫ (p ⋙ pr₁).map φ := by
    funext φ
    have hn := γ₁.hom.naturality (p.map φ)
    dsimp at hn
    simp [hn]
  exact hk ▸ ((γ₁.app (p.obj W)).homToEquiv.bijective.comp ((hD W).comp (hw W)))

end LanglandsSpectral
