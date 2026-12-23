/-
Coupons of strands that pass a turned line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Retract
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Conjugate
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.LineTurns
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.LineSlides

/-!
# Coupons of strands past a turned line

A coupon of strands of `C_A` slides past a turned line that both strands pass.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_passDual`, `strandCoupon_passDualBar`.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y X' Y' : D.CrossingObject}
  (f : pairObject X Y ⟶ pairObject X' Y') (i : Fin 2)

/-- A coupon of strands carries the weight on its left region. -/
theorem strandCoupon_leftWeight (g : D.A ⟶ D.A) :
    actLeftBy X.bimodule.actLeft g ▷ Y.X ≫ strandCoupon f =
      strandCoupon f ≫ actLeftBy X'.bimodule.actLeft g ▷ Y'.X := by
  have h := actLeftBy_naturality (strandCoupon_left f) g
  rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h

/-- A coupon of strands carries the weight on its right region. -/
theorem strandCoupon_rightWeight (g : D.A ⟶ D.A) :
    X.X ◁ actRightBy Y.bimodule.actRight g ≫ strandCoupon f =
      strandCoupon f ≫ X'.X ◁ actRightBy Y'.bimodule.actRight g := by
  have h := actRightBy_naturality (strandCoupon_right f) g
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

omit [IsIdempotentComplete C] in
variable (X Y) in
/-- The weights of a turn of two strands are those outside them, after the contraction. -/
theorem contraction_turnWeight :
    contraction X.bimodule.actRight Y.bimodule.actLeft ≫
        ((X.leftWeight.inv ≫ X.rightWeight.hom) ⊗ₘ (Y.leftWeight.inv ≫ Y.rightWeight.hom)) =
      contraction X.bimodule.actRight Y.bimodule.actLeft ≫ X.leftWeight.inv ▷ Y.X ≫
        X.X ◁ Y.rightWeight.hom := by
  have h1 : X.leftWeight.inv ▷ Y.X ≫ contraction X.bimodule.actRight Y.bimodule.actLeft =
      contraction X.bimodule.actRight Y.bimodule.actLeft ≫ X.leftWeight.inv ▷ Y.X :=
    whiskerRight_comp_contraction D (actLeftBy_actRight X.bimodule.actLeft_actRight _)
  have h2 : contraction X.bimodule.actRight Y.bimodule.actLeft ≫ X.rightWeight.hom ▷ Y.X =
      contraction X.bimodule.actRight Y.bimodule.actLeft ≫ X.X ◁ Y.leftWeight.hom :=
    contraction_actRightBy X.bimodule.actRight_mul Y.bimodule.mul_actLeft D.isCentralEnd_psi
  rw [MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% h1, reassoc_of% h2, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
  simp [reassoc_of% h1]

omit [IsIdempotentComplete C] in
variable (X) in
/-- The weight of a turn is right linear. -/
theorem turnWeight_right : (X.leftWeight.inv ≫ X.rightWeight.hom) ▷ D.A ≫ X.bimodule.actRight =
    X.bimodule.actRight ≫ X.leftWeight.inv ≫ X.rightWeight.hom := by
  have h1 : X.leftWeight.inv ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ X.leftWeight.inv :=
    actLeftBy_actRight X.bimodule.actLeft_actRight _
  have h2 : X.rightWeight.hom ▷ D.A ≫ X.bimodule.actRight =
      X.bimodule.actRight ≫ X.rightWeight.hom :=
    whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right
  rw [comp_whiskerRight_assoc, h2, reassoc_of% h1]

omit [IsIdempotentComplete C] in
variable (X) in
/-- The weight of a turn is left linear. -/
theorem turnWeight_left : D.A ◁ (X.leftWeight.inv ≫ X.rightWeight.hom) ≫ X.bimodule.actLeft =
    X.bimodule.actLeft ≫ X.leftWeight.inv ≫ X.rightWeight.hom := by
  have h1 : D.A ◁ X.leftWeight.inv ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ X.leftWeight.inv :=
    whiskerLeft_actLeftBy X.bimodule.mul_actLeft D.isCentralEnd_psi_inv.mul_left
      D.isCentralEnd_psi_inv.mul_right
  have h2 : D.A ◁ X.rightWeight.hom ≫ X.bimodule.actLeft =
      X.bimodule.actLeft ≫ X.rightWeight.hom :=
    actRightBy_actLeft X.bimodule.actLeft_actRight _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, h2, reassoc_of% h1]

/-- A coupon of strands carries the weights of a turn. -/
theorem strandCoupon_turnWeight :
    strandCoupon f ≫ ((X'.leftWeight.inv ≫ X'.rightWeight.hom) ⊗ₘ
        (Y'.leftWeight.inv ≫ Y'.rightWeight.hom)) =
      ((X.leftWeight.inv ≫ X.rightWeight.hom) ⊗ₘ (Y.leftWeight.inv ≫ Y.rightWeight.hom)) ≫
        strandCoupon f := by
  have h1 : X.leftWeight.inv ▷ Y.X ≫ strandCoupon f = strandCoupon f ≫ X'.leftWeight.inv ▷ Y'.X :=
    strandCoupon_leftWeight f _
  have h2 : X.X ◁ Y.rightWeight.hom ≫ strandCoupon f =
      strandCoupon f ≫ X'.X ◁ Y'.rightWeight.hom := strandCoupon_rightWeight f _
  have h3 := contraction_natural (turnWeight_right X) (turnWeight_left Y)
  calc
    _ = X.leftWeight.inv ▷ Y.X ≫ X.X ◁ Y.rightWeight.hom ≫ strandCoupon f := by
      rw [← strandCoupon_contraction_assoc f, contraction_turnWeight,
        strandCoupon_contraction_assoc, h2, reassoc_of% h1]
    _ = _ := by
      conv_rhs => rw [← contraction_strandCoupon f, reassoc_of% h3,
        reassoc_of% contraction_turnWeight X Y, h2, reassoc_of% h1, contraction_strandCoupon_assoc]
      rw [h2, reassoc_of% h1]

/-- **A coupon of strands slides past a turned line.** -/
theorem strandCoupon_passDual :
    (D.Tᘁ : C) ◁ strandCoupon f ≫ crossPairBar (passDual X' i) (passDual Y' i) =
      crossPairBar (passDual X i) (passDual Y i) ≫ strandCoupon f ▷ (D.Tᘁ : C) := by
  have h1 : ∀ Z : D.CrossingObject,
      (D.Tᘁ : C) ◁ (Z.leftWeight.inv ≫ Z.rightWeight.hom) ≫ passDual Z i =
        D.bendCrossing (Z.sigma i) ≫ (Z.leftWeight.inv ≫ Z.rightWeight.hom) ▷ (D.Tᘁ : C) := by
    intro Z
    rw [passDual, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  have h2 : ∀ Z W : D.CrossingObject, (D.Tᘁ : C) ◁ ((Z.leftWeight.inv ≫ Z.rightWeight.hom) ⊗ₘ
      (W.leftWeight.inv ≫ W.rightWeight.hom)) ≫ crossPairBar (passDual Z i) (passDual W i) =
        D.bendCrossing (pairSigma Z W i) ≫ ((Z.leftWeight.inv ≫ Z.rightWeight.hom) ⊗ₘ
          (W.leftWeight.inv ≫ W.rightWeight.hom)) ▷ (D.Tᘁ : C) := by
    intro Z W
    rw [crossPairBar_natural (h1 Z) (h1 W), bendCrossing_crossPair]
  have h3 := bendCrossing_naturality D (strandCoupon f) (strandCoupon_sigma f i)
  have h4 := strandCoupon_turnWeight f
  rw [← cancel_epi ((D.Tᘁ : C) ◁ ((X.leftWeight.inv ≫ X.rightWeight.hom) ⊗ₘ
      (Y.leftWeight.inv ≫ Y.rightWeight.hom))), reassoc_of% h2 X Y,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← h4, MonoidalCategory.whiskerLeft_comp_assoc, h2,
    reassoc_of% h3, ← comp_whiskerRight, ← comp_whiskerRight, h4]

/-- **A coupon of strands slides back past a turned line.** -/
theorem strandCoupon_passDualBar :
    strandCoupon f ▷ (D.Tᘁ : C) ≫ crossPair (passDualBar X' i) (passDualBar Y' i) =
      crossPair (passDualBar X i) (passDualBar Y i) ≫ (D.Tᘁ : C) ◁ strandCoupon f := by
  have h1 : ∀ Z : D.CrossingObject,
      (Z.leftWeight.inv ≫ Z.rightWeight.hom) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (Z.sigmaBar i) =
        passDualBar Z i ≫ (D.Tᘁ : C) ◁ (Z.leftWeight.inv ≫ Z.rightWeight.hom) := by
    intro Z
    rw [passDualBar, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h2 : ∀ Z W : D.CrossingObject, ((Z.leftWeight.inv ≫ Z.rightWeight.hom) ⊗ₘ
      (W.leftWeight.inv ≫ W.rightWeight.hom)) ▷ (D.Tᘁ : C) ≫
        D.bendCrossingBar (pairSigmaBar Z W i) = crossPair (passDualBar Z i) (passDualBar W i) ≫
          (D.Tᘁ : C) ◁ ((Z.leftWeight.inv ≫ Z.rightWeight.hom) ⊗ₘ
            (W.leftWeight.inv ≫ W.rightWeight.hom)) := by
    intro Z W
    rw [← crossPair_natural (h1 Z) (h1 W), bendCrossingBar_crossPairBar D D.isRibbon]
  have h3 := bendCrossingBar_naturality D (strandCoupon f) (strandCoupon_sigmaBar f i)
  have h4 := strandCoupon_turnWeight f
  rw [← cancel_mono ((D.Tᘁ : C) ◁ ((X'.leftWeight.inv ≫ X'.rightWeight.hom) ⊗ₘ
      (Y'.leftWeight.inv ≫ Y'.rightWeight.hom))), Category.assoc, Category.assoc, ← h2,
    ← comp_whiskerRight_assoc, h4, comp_whiskerRight_assoc, h3, reassoc_of% h2,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h4]

end FurtherTheorems.GeneralisedOrbifolds

end
