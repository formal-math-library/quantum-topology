import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Injectivity of base change in homotopy categories

In a strictly commutative square of left adjoints with invertible exchange map, a map into the
image of a value of the first right adjoint is determined by its image followed by that of the
counit.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13.

## Main results

* `LanglandsSpectral.CurveClasses.injective_map_comp_counit_of_isExchangeEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace LanglandsSpectral.CurveClasses

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- **Base change is injective on maps into values of the right adjoint.** -/
theorem injective_map_comp_counit_of_isExchangeEquivalence (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D') (hu : a ≫ F' = F ≫ b)
    (h : IsExchangeEquivalence adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom)) (y : D.obj _⦋0⦌)
    (Z : hoFunctor.obj C'.obj) :
    Function.Injective fun φ : Z ⟶ Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y)) =>
      (HoCat.functor F').map φ ≫ eqToHom (congrArg (fun w : C ⟶ D' =>
          Truncated.HomotopyCategory.mk (V := (truncation 2).obj D'.obj)
            (w.hom.app _ (G.hom.app _ y))) hu) ≫
        (HoCat.functor b).map (adj.homotopyCategoryAdjunction.counit.app
          (Truncated.HomotopyCategory.mk y)) := by
  obtain ⟨d, d₀, d₁, hd, hε⟩ := Adjunction.exists_isExchangeMap_component adj adj' a b
    (fst _ Δ[1] ≫ (a ≫ F').hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  obtain ⟨d', hd', hinv⟩ := h
  have := (TwoCells.isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := b ≫ G') d d₀ d₁).1
    ((Adjunction.isInvertibleTransformation_iff_of_isExchangeMap hd' hd).1 hinv) y
  intro φ ψ hφ
  have h1 := hε y
  rw [HoCat.component_fst_eqToHom hu] at h1
  refine (cancel_mono (HoCat.component (f := G ≫ a) (g := b ≫ G') d d₀ d₁ y)).1 ?_
  apply (adj'.homotopyCategoryAdjunction.homEquiv Z
    (Truncated.HomotopyCategory.mk (b.hom.app _ y))).symm.injective
  have key : ∀ χ : Z ⟶ Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y)),
      (adj'.homotopyCategoryAdjunction.homEquiv Z
        (Truncated.HomotopyCategory.mk (b.hom.app _ y))).symm
          (χ ≫ HoCat.component (f := G ≫ a) (g := b ≫ G') d d₀ d₁ y) =
        (HoCat.functor F').map χ ≫ (HoCat.functor F').map
            (HoCat.component (f := G ≫ a) (g := b ≫ G') d d₀ d₁ y) ≫
          adj'.homotopyCategoryAdjunction.counit.app
            (Truncated.HomotopyCategory.mk (b.hom.app _ y)) := fun χ =>
    (CategoryTheory.Adjunction.homEquiv_counit _ _ _ _).trans
      ((congrArg (· ≫ _) ((HoCat.functor F').map_comp _ _)).trans (Category.assoc _ _ _))
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  exact ((congrArg ((HoCat.functor F').map φ ≫ ·) h1).trans hφ).trans
    (congrArg ((HoCat.functor F').map ψ ≫ ·) h1).symm

end LanglandsSpectral.CurveClasses
