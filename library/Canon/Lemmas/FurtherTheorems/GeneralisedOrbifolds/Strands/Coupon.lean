/-
Coupons of strands of `C_A` beside lines.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BackSlide
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleIso

/-!
# Coupons of strands beside lines

A morphism between two products of `C_A` is a coupon of two strands in `C`.  It absorbs the
contraction between its strands and slides past a line that both strands cross.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon`: the coupon of a morphism.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_pass`: a line passes between the strands.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

section Pass

variable {X Y X' Y' : D.CrossingObject} (i : Fin 2)

/-- The contraction between two strands opens as the second crosses the line between them. -/
theorem sigma_contraction :
    X.sigma i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫
        D.T ◁ contraction X.bimodule.actRight Y.bimodule.actLeft =
      (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.above i ≫ (α_ X.X D.T Y.X).inv ≫ X.sigma i ▷ Y.X ≫
        (α_ D.T X.X Y.X).hom := by
  have e := contraction_natural (g := 𝟙 Y.X) (l := Y.bimodule.actLeft)
    (l' := Y.bimodule.actLeft) (X.isCrossing_sigma i).right.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  rw [← cancel_mono (α_ D.T X.X Y.X).inv]
  simpa using e

/-- The contraction between two strands passes to the first and the line that the second
crosses. -/
theorem contraction_sigma :
    contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T ≫ (α_ X.X Y.X D.T).hom ≫
        X.X ◁ Y.sigma i =
      (α_ X.X Y.X D.T).hom ≫ X.X ◁ Y.sigma i ≫ (α_ X.X D.T Y.X).inv ≫ X.below ▷ Y.X ≫
        (α_ X.X D.T Y.X).hom := by
  have e := contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
    (r' := X.bimodule.actRight) (by simp) (Y.isCrossing_sigma i).left.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← cancel_epi (α_ X.X Y.X D.T).inv]
  simpa using e.symm

end Pass

variable [IsIdempotentComplete C] {X Y X' Y' : D.CrossingObject}

/-- **The coupon of two strands** that a morphism between two products of `C_A` gives. -/
def strandCoupon (f : pairObject X Y ⟶ pairObject X' Y') : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X :=
  pairProj X Y ≫ f.1 ≫ pairIncl X' Y'

variable (f : pairObject X Y ⟶ pairObject X' Y') (i : Fin 2)

/-- A coupon of strands absorbs the contraction below it. -/
@[reassoc]
theorem contraction_strandCoupon :
    contraction X.bimodule.actRight Y.bimodule.actLeft ≫ strandCoupon f = strandCoupon f := by
  rw [strandCoupon, ← pairProj_incl]
  simp

/-- A coupon of strands absorbs the contraction above it. -/
@[reassoc]
theorem strandCoupon_contraction :
    strandCoupon f ≫ contraction X'.bimodule.actRight Y'.bimodule.actLeft = strandCoupon f := by
  rw [strandCoupon, ← pairProj_incl]
  simp

/-- The inclusion of a product crosses a line as the pair does. -/
@[reassoc]
theorem pairIncl_sigma :
    pairIncl X Y ▷ D.T ≫ pairSigma X Y i = (pairObject X Y).sigma i ≫ D.T ◁ pairIncl X Y := by
  have h : pairSigma X Y i ≫ D.T ◁ contraction X.bimodule.actRight Y.bimodule.actLeft =
      pairSigma X Y i :=
    crossPair_whiskerLeft_contraction (X.isCrossing_sigma i).right (Y.sigma_above i)
  have h' : contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T ≫ pairSigma X Y i =
      pairSigma X Y i :=
    contraction_whiskerRight_crossPair (X.below_sigma i) (Y.isCrossing_sigma i).left
  rw [← cancel_epi (pairProj X Y ▷ D.T), reassoc_of% pairProj_sigma X Y i,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, pairProj_incl, h, h']

/-- A coupon of strands slides past a line that both strands cross. -/
theorem strandCoupon_sigma :
    strandCoupon f ▷ D.T ≫ pairSigma X' Y' i = pairSigma X Y i ≫ D.T ◁ strandCoupon f := by
  simp only [strandCoupon, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [pairIncl_sigma, reassoc_of% sigma_naturality f i, reassoc_of% pairProj_sigma X Y i]

/-- **A line passes a coupon of strands**: crossing below it is crossing above it up to a crossing
back of the second strand. -/
theorem strandCoupon_pass_sigma :
    X.sigma i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ strandCoupon f =
      (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar i ≫ (α_ X.X Y.X D.T).inv ≫ strandCoupon f ▷ D.T ≫
        pairSigma X' Y' i := by
  conv_lhs => rw [← contraction_strandCoupon, MonoidalCategory.whiskerLeft_comp,
    reassoc_of% sigma_contraction, ← Y.sigmaBar_sigma i]
  rw [strandCoupon_sigma]
  simp [pairSigma, crossPair]

/-- **A line passes between the strands of a coupon.** -/
theorem strandCoupon_pass :
    X.sigma i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ strandCoupon f ≫ (α_ D.T X'.X Y'.X).inv ≫
        X'.sigmaBar i ▷ Y'.X =
      (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar i ≫ (α_ X.X Y.X D.T).inv ≫ strandCoupon f ▷ D.T ≫
        (α_ X'.X Y'.X D.T).hom ≫ X'.X ◁ Y'.sigma i ≫ (α_ X'.X D.T Y'.X).inv := by
  have e : strandCoupon f ▷ D.T ≫ (α_ X'.X Y'.X D.T).hom ≫ X'.X ◁ Y'.sigma i ≫
      (α_ X'.X D.T Y'.X).inv ≫ X'.below ▷ Y'.X =
        strandCoupon f ▷ D.T ≫ (α_ X'.X Y'.X D.T).hom ≫ X'.X ◁ Y'.sigma i ≫
          (α_ X'.X D.T Y'.X).inv := by
    rw [← cancel_mono (α_ X'.X D.T Y'.X).hom]
    simp only [Category.assoc]
    rw [← contraction_sigma, ← comp_whiskerRight_assoc, strandCoupon_contraction]
    simp
  rw [reassoc_of% strandCoupon_pass_sigma f i, ← e, ← X'.sigma_sigmaBar i]
  simp [pairSigma, crossPair]

/-- A coupon of strands is linear on the left. -/
theorem strandCoupon_left :
    D.A ◁ strandCoupon f ≫ actFirstLeft X'.bimodule.actLeft Y'.X =
      actFirstLeft X.bimodule.actLeft Y.X ≫ strandCoupon f := by
  have e : D.A ◁ pairIncl X' Y' ≫ actFirstLeft X'.bimodule.actLeft Y'.X =
      (pairObject X' Y').bimodule.actLeft ≫ pairIncl X' Y' :=
    tensorOverIncl_left X'.bimodule Y'.bimodule D.comul_mul
  simp only [strandCoupon, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e, reassoc_of% f.2.1, pairProj_left_assoc]

/-- A coupon of strands is linear on the right. -/
theorem strandCoupon_right :
    strandCoupon f ▷ D.A ≫ actSecondRight Y'.bimodule.actRight X'.X =
      actSecondRight Y.bimodule.actRight X.X ≫ strandCoupon f := by
  have e : pairIncl X' Y' ▷ D.A ≫ actSecondRight Y'.bimodule.actRight X'.X =
      (pairObject X' Y').bimodule.actRight ≫ pairIncl X' Y' :=
    tensorOverIncl_right X'.bimodule Y'.bimodule D.comul_mul
  simp only [strandCoupon, comp_whiskerRight, Category.assoc]
  rw [e, reassoc_of% f.2.2.1, pairProj_right_assoc]

/-- **A line passes a coupon of strands back**: crossing back above it is crossing back below it
up to a crossing of the second strand. -/
theorem strandCoupon_pass_back :
    D.T ◁ strandCoupon f ≫ (α_ D.T X'.X Y'.X).inv ≫ X'.sigmaBar i ▷ Y'.X =
      (α_ D.T X.X Y.X).inv ≫ X.sigmaBar i ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar i ≫
        (α_ X.X Y.X D.T).inv ≫ strandCoupon f ▷ D.T ≫ (α_ X'.X Y'.X D.T).hom ≫
          X'.X ◁ Y'.sigma i ≫ (α_ X'.X D.T Y'.X).inv := by
  have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
    (strandCoupon_left f)
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← strandCoupon_pass, ← comp_whiskerRight_assoc, X.sigmaBar_sigma i, ← reassoc_of% e,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, X'.above_sigmaBar i]

end FurtherTheorems.GeneralisedOrbifolds

end
