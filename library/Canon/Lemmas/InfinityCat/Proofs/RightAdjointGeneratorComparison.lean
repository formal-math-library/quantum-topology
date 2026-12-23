import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Proofs.TransformationGenerator

/-!
# Comparing right adjoints on a compact generator

Let `F₁ : P ⟶ H` and `F₂ : P ⟶ Y` have right adjoints `G₁` and `G₂`, let `Q : H ⟶ Y` be a
functor and `θ : F₂ ⟶ F₁ ≫ Q` a transformation, the categories `P` and `H` being stable.  If `θ`
exhibits the image of a compact generator `x` of `P` under `F₁` as universal under `F₂ x` for
maps into values of `Q`, then the mate of `θ` identifies `G₁` with `Q ≫ G₂`, these functors being
exact: composition with it is bijective on maps out of `x`.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `InfinityCat.Adjunction.areNaturallyEquivalent_of_bijective_on_generator`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {P H Y : SSet.QCat.{u}} {F₁ : P ⟶ H} {G₁ : H ⟶ P} {F₂ : P ⟶ Y} {G₂ : Y ⟶ P} {Q : H ⟶ Y}

/-- **The right adjoints agree on values of `Q` when the comparison is universal at a compact
generator.** -/
theorem areNaturallyEquivalent_of_bijective_on_generator [UnivLE.{w, u}]
    (adj₁ : InfinityCat.Adjunction F₁ G₁) (adj₂ : InfinityCat.Adjunction F₂ G₂)
    (hP : IsStableCategory P.obj) (hH : IsStableCategory H.obj)
    (hH' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) H.obj)
    (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) G₁.hom)
    (hG₀ : ∀ d, IsZeroVertex H.obj d → IsZeroVertex P.obj (G₁.hom.app _ d))
    (hQ : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (Q.hom ≫ G₂.hom))
    (hQ₀ : ∀ d, IsZeroVertex H.obj d → IsZeroVertex P.obj ((Q.hom ≫ G₂.hom).app _ d))
    (θ : P.obj ⊗ Δ[1] ⟶ Y.obj) (θ₀ : ι₀ ≫ θ = F₂.hom) (θ₁ : ι₁ ≫ θ = (F₁ ≫ Q).hom)
    {x : P.obj _⦋0⦌} (hx : IsCompactGenerator.{w} x)
    (hbij : ∀ d : H.obj _⦋0⦌, Function.Bijective fun g :
        HomotopyCategory.mk (V := (truncation 2).obj H.obj) (F₁.hom.app _ x) ⟶
          HomotopyCategory.mk d =>
      HoCat.component θ θ₀ θ₁ x ≫ (HoCat.functor Q).map g) :
    AreNaturallyEquivalent G₁.hom (Q.hom ≫ G₂.hom) := by
  have α₀ : ι₀ ≫ θ = (𝟙 P ≫ F₂).hom := θ₀
  obtain ⟨d, d₀, d₁, -, hd⟩ := exists_isExchangeMap adj₁ adj₂ (𝟙 P) Q θ α₀ θ₁
  have d₀' : ι₀ ≫ d = G₁.hom := d₀.trans (Category.comp_id _)
  refine ⟨d, d₀', d₁, isInvertibleTransformation_of_bijective_of_isCompactGenerator
    (f := G₁) (g := Q ≫ G₂) hH hP hH' hG hG₀ hQ hQ₀ d d₀' d₁ hx fun c => ?_⟩
  let L₁ := adj₁.homotopyCategoryAdjunction
  let L₂ := adj₂.homotopyCategoryAdjunction
  let τ : HoCat.functor F₂ ⟶ HoCat.functor (F₁ ≫ Q) := homotopyNatTrans θ θ₀ θ₁
  let X := HomotopyCategory.mk (V := (truncation 2).obj P.obj) x
  let Z := HomotopyCategory.mk (V := (truncation 2).obj H.obj) c
  -- the component of the mate
  have hc : HoCat.component (f := G₁) (g := Q ≫ G₂) d d₀' d₁ c =
      L₂.unit.app ((HoCat.functor G₁).obj Z) ≫
        (HoCat.functor G₂).map (τ.app ((HoCat.functor G₁).obj Z)) ≫
          (HoCat.functor G₂).map ((HoCat.functor Q).map (L₁.counit.app Z)) := by
    have h := toHo_mateEquiv_app adj₁.twoCellAdjunction adj₂.twoCellAdjunction
      (twoCell (f := 𝟙 P ≫ F₂) (g := F₁ ≫ Q) θ α₀ θ₁) c
    refine ((toHo_twoCell_app (f := G₁ ≫ 𝟙 P) (g := Q ≫ G₂) d d₀ d₁ c).symm.trans
      ((congrArg (fun m => (toHo.map m).app (HomotopyCategory.mk c)) hd).trans h)).trans ?_
    refine congrArg₂ (· ≫ ·) (toHo_twoCell_app (f := 𝟙 P) (g := F₂ ≫ G₂) adj₂.unit
      adj₂.ι₀_unit adj₂.ι₁_unit _) (congrArg₂ (fun a b => (HoCat.functor G₂).map a ≫
        (HoCat.functor G₂).map ((HoCat.functor Q).map b))
        (toHo_twoCell_app (f := 𝟙 P ≫ F₂) (g := F₁ ≫ Q) θ α₀ θ₁ _)
        (toHo_twoCell_app (f := G₁ ≫ F₁) (g := 𝟙 H) adj₁.counit adj₁.ι₀_counit adj₁.ι₁_counit c))
  -- it is the transpose of composition with the component at the generator
  have key : (fun γ : X ⟶ (HoCat.functor G₁).obj Z =>
      γ ≫ HoCat.component (f := G₁) (g := Q ≫ G₂) d d₀' d₁ c) =
      (fun a => L₂.homEquiv X ((HoCat.functor Q).obj Z) a) ∘
        (fun g : (HoCat.functor F₁).obj X ⟶ Z => τ.app X ≫ (HoCat.functor Q).map g) ∘
          (fun γ => (L₁.homEquiv X Z).symm γ) := funext fun γ => by
    change _ = L₂.homEquiv X _ (τ.app X ≫ (HoCat.functor Q).map ((L₁.homEquiv X Z).symm γ))
    rw [hc, Adjunction.homEquiv_counit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← functor_comp_map]
    erw [← NatTrans.naturality_assoc τ γ]
    simp only [Functor.map_comp]
    erw [← L₂.unit.naturality_assoc γ]
    rfl
  refine (congrArg Function.Bijective key).mpr ?_
  exact (L₂.homEquiv X _).bijective.comp ((hbij c).comp (L₁.homEquiv X Z).symm.bijective)

end InfinityCat.Adjunction

end
