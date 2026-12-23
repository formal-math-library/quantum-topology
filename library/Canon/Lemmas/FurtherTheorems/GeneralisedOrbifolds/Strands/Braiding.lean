/-
The braiding of two strands of `C_A` past a line.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Coupon

/-!
# The braiding of two strands past a line

The coupon of the braiding of two objects of `C_A` takes crossings of a line onto two different
sheets past each other; above the line the strands are braided in `C`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_braiding`, `strandCoupon_braiding_inv`,
  `braiding_strandCoupon`: the coupons of the braiding and of its inverse.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

omit [IsIdempotentComplete C] in
/-- Crossings onto the two sheets absorb the contraction between the strands. -/
theorem contraction_mixedPairSwap :
    contraction Y.bimodule.actRight X.bimodule.actLeft ▷ D.T ≫ mixedPairSwap X Y =
      mixedPairSwap X Y :=
  contraction_whiskerRight_crossPair (Y.below_sigma 0) (X.isCrossing_sigma 1).left

/-- **The coupon of the braiding** takes a crossing onto the second and one onto the first sheet
past each other. -/
theorem strandCoupon_braiding :
    strandCoupon (pairBraiding X Y).hom ▷ D.T ≫ mixedPairSwap X Y =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom := by
  rw [strandCoupon, pairProj_pairBraiding_assoc, pairProj_incl, comp_whiskerRight, Category.assoc,
    contraction_mixedPairSwap]
  have e : contraction (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft ≫
      mixedPairSwap X Y = mixedPairSwap X Y := contraction_crossPair (X.below_sigma 1)
  rw [← doubleCrossing_mixedPairSwap, ← bubbleBraiding_whiskerRight_below, Category.assoc, e]

/-- **The coupon of the inverse braiding.** -/
theorem strandCoupon_braiding_inv :
    strandCoupon (pairBraiding X Y).inv ▷ D.T ≫ mixedPair X Y =
      mixedPairSwap X Y ≫ D.T ◁ (β_ X.X Y.X).inv := by
  have e : strandCoupon (pairBraiding X Y).inv ≫ strandCoupon (pairBraiding X Y).hom =
      contraction Y.bimodule.actRight X.bimodule.actLeft := by
    have h : (pairBraiding X Y).inv.1 ≫ (pairBraiding X Y).hom.1 = 𝟙 _ :=
      congrArg Subtype.val (pairBraiding X Y).inv_hom_id
    simp only [strandCoupon, Category.assoc]
    rw [pairIncl_proj_assoc, reassoc_of% h, pairProj_incl]
  rw [← cancel_mono (D.T ◁ (β_ X.X Y.X).hom), Category.assoc, ← strandCoupon_braiding,
    ← comp_whiskerRight_assoc, e, contraction_mixedPairSwap, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

omit [IsIdempotentComplete C] in
/-- The braided strands absorb the crossings back and forth. -/
theorem crossPairBar_braiding_absorb :
    crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫ mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫
      mixedPairBar X Y = D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y := by
  let R₀ := contraction (actFirstRight false (D.actAt 0) X.X) Y.bimodule.actLeft
  let R₁ := contraction (actFirstRight true (D.actAt 1) Y.X) X.bimodule.actLeft
  have e1 : crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫ mixedPair X Y =
      (α_ D.T X.X Y.X).inv ≫ X.above 1 ▷ Y.X ≫ R₀ ≫ (α_ D.T X.X Y.X).hom := by
    simp only [mixedPair, crossPairBar, crossPair, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.sigmaBar_sigma 0, ← X.sigmaBar_sigma 1,
      comp_whiskerRight, Category.assoc, reassoc_of% sigma_one_whiskerRight_contraction X Y]
  have h₀ : R₀ = (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫
      Y.above 0 ▷ X.X ≫ (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫
        (α_ D.T X.X Y.X).inv := contraction_actFirstRight false _ _ _
  have h₁ : R₁ = (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫ (α_ D.T X.X Y.X).inv ≫
      X.above 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫
        (α_ D.T Y.X X.X).inv := contraction_actFirstRight true _ _ _
  have e2 : (α_ D.T Y.X X.X).inv ≫ Y.above 0 ▷ X.X ≫ (α_ D.T Y.X X.X).hom ≫ mixedPairBar X Y =
      mixedPairBar X Y := by
    simp only [mixedPairBar, crossPairBar, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, Y.above_sigmaBar 0]
  have e3 : (α_ D.T Y.X X.X).inv ≫ R₁ ≫ (α_ D.T Y.X X.X).hom ≫ mixedPairBar X Y =
      mixedPairBar X Y := by
    have h : actFirstRight true (D.actAt 1) Y.X ≫ Y.sigmaBar 0 =
        Y.sigmaBar 0 ▷ D.A ≫ actSecondRight (D.actAt 1) Y.X :=
      (Y.isCrossingBar_sigmaBar 0).rightOther
    have e : R₁ ≫ Y.sigmaBar 0 ▷ X.X =
        Y.sigmaBar 0 ▷ X.X ≫ (α_ Y.X D.T X.X).hom ≫ Y.X ◁ X.above 1 ≫ (α_ Y.X D.T X.X).inv := by
      have e' := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
        (l' := X.bimodule.actLeft) h.symm (by simp)
      simp only [tensorHom_id, contraction_actSecondRight] at e'
      exact e'.symm
    simp only [mixedPairBar, crossPairBar, Iso.hom_inv_id_assoc]
    rw [reassoc_of% e, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, X.above_sigmaBar 1]
  have e4 : (α_ D.T X.X Y.X).inv ≫ X.above 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫
      D.T ◁ (β_ X.X Y.X).hom = D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫ R₁ ≫
        (α_ D.T Y.X X.X).hom := by
    rw [h₁]
    simp
  have e5 : R₀ ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y =
      (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y := by
    rw [h₀]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, e2]
  rw [← Category.assoc (crossPairBar _ _), e1]
  simp only [Category.assoc]
  rw [e5, reassoc_of% e4, e3]

/-- **The coupon of the braiding** takes crossings back past each other. -/
theorem braiding_strandCoupon :
    crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫ strandCoupon (pairBraiding X Y).hom ▷ D.T =
      D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y := by
  let c := strandCoupon (pairBraiding X Y).hom
  have e : c ▷ D.T ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.below ≫ (α_ Y.X X.X D.T).inv =
      contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫ c ▷ D.T := by
    have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) (strandCoupon_right (pairBraiding X Y).hom) (by simp)
    rw [tensorHom_id, contraction_actSecondRight] at h
    exact h
  rw [← crossPairBar_braiding_absorb, ← reassoc_of% strandCoupon_braiding X Y,
    mixedPairSwap_mixedPairBar, reassoc_of% e,
    reassoc_of% crossPairBar_contraction (a := X.sigmaBar 1) (Y.sigmaBar_below 0),
    ← comp_whiskerRight, strandCoupon_contraction]

end FurtherTheorems.GeneralisedOrbifolds

end
