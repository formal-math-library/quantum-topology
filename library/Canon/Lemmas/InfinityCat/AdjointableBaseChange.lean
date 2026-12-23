import Canon.Lemmas.CategoryTheory.Bicategory.MateUnique
import Canon.Lemmas.InfinityCat.LeftExchange

/-!
# Base change and mates

Base change for the left adjoints of a square of infinity-categories says that the mate of its
filling is an isomorphism in the homotopy 2-category.  So one mate is enough, and the choice of the
left adjoints does not matter.

See more: Lurie, *Higher Algebra*, 4.7.4.13.

## Main results

* `LanglandsSpectral.satisfiesLeftBaseChange_iff_isIso`,
  `LanglandsSpectral.satisfiesLeftBaseChange_iff_of_isExchangeMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.TwoCells

namespace LanglandsSpectral

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
  {a : C ⟶ C'} {b : D ⟶ D'} {β : D.obj ⊗ Δ[1] ⟶ C'.obj}

/-- A transformation that has `β` as its exchange map is the mate of `β` in the homotopy
2-category. -/
theorem twoCell_eq_mateEquiv_symm {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {δ : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (h : IsExchangeMap adj adj' a b δ β) :
    twoCell (f := a ≫ F') (g := F ≫ b) δ h.1 h.2.1 =
      (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction).symm
        (twoCell (f := G ≫ a) (g := b ≫ G') β h.2.2.1 h.2.2.2.1) := by
  obtain ⟨d, d₀, d₁, hd, e⟩ := Adjunction.exists_isExchangeMap adj adj' a b δ h.1 h.2.1
  rw [Equiv.eq_symm_apply, ← e]
  exact Adjunction.twoCell_eq_of_isExchangeMap hd h

/-- Base change for the left adjoints says that the mate is an isomorphism in the homotopy
2-category. -/
theorem satisfiesLeftBaseChange_iff_isIso (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (β₀ : ι₀ ≫ β = (G ≫ a).hom)
    (β₁ : ι₁ ≫ β = (b ≫ G').hom) :
    SatisfiesLeftBaseChange adj adj' a b β ↔
      IsIso ((Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction).symm
        (twoCell (f := G ≫ a) (g := b ≫ G') β β₀ β₁)) := by
  constructor
  · rintro ⟨⟨δ, h⟩, H⟩
    rw [← twoCell_eq_mateEquiv_symm h]
    exact isIso_twoCell _ _ _ (H δ h)
  · refine fun H => ⟨Adjunction.exists_isExchangeMap_left adj adj' β₀ β₁, fun δ h => ?_⟩
    exact @isInvertibleTransformation_of_isIso_twoCell _ _ (a ≫ F') (F ≫ b) δ h.1 h.2.1
      ((congrArg (fun m => IsIso m) (twoCell_eq_mateEquiv_symm h)).mpr H)

/-- **One mate is enough**: a square satisfies base change for the left adjoints exactly if one of
its mates is invertible. -/
theorem satisfiesLeftBaseChange_iff_of_isExchangeMap {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {δ : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (h : IsExchangeMap adj adj' a b δ β) :
    SatisfiesLeftBaseChange adj adj' a b β ↔ IsInvertibleTransformation δ := by
  refine ⟨fun H => H.2 δ h, fun H => ?_⟩
  rw [satisfiesLeftBaseChange_iff_isIso adj adj' h.2.2.1 h.2.2.2.1, ← twoCell_eq_mateEquiv_symm h]
  exact isIso_twoCell _ _ _ H

end LanglandsSpectral
