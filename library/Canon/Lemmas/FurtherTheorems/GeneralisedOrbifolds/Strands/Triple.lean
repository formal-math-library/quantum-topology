/-
Coupons of three strands of `C_A`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Coupon
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Braided

/-!
# Coupons of three strands

A morphism between products of three objects of `C_A` is a coupon of three strands in `C`.  For
composites of morphisms of two neighbours it is the composite of their coupons.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.tripleCoupon`: the coupon of a morphism.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.tripleCoupon_outer`, `tripleCoupon_inner`,
  `tripleCoupon_two`, `tripleCoupon_two_back`: the coupons of composites of morphisms of neighbours.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y Z X' Y' Z' X'' Y'' Z'' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

/-- The projection of three strands onto the product of their objects. -/
def tripleProj (X Y Z : D.CrossingObject) :
    (X.X ⊗ Y.X) ⊗ Z.X ⟶ ((X ⊗ Y) ⊗ Z : D.CrossingObject).X :=
  pairProj X Y ▷ Z.X ≫ pairProj (X ⊗ Y) Z

/-- The inclusion of a product of three objects into their strands. -/
def tripleIncl (X Y Z : D.CrossingObject) :
    ((X ⊗ Y) ⊗ Z : D.CrossingObject).X ⟶ (X.X ⊗ Y.X) ⊗ Z.X :=
  pairIncl (X ⊗ Y) Z ≫ pairIncl X Y ▷ Z.X

/-- **The coupon of three strands** of a morphism. -/
def tripleCoupon (F : (X ⊗ Y) ⊗ Z ⟶ (X' ⊗ Y') ⊗ Z') :
    (X.X ⊗ Y.X) ⊗ Z.X ⟶ (X'.X ⊗ Y'.X) ⊗ Z'.X :=
  tripleProj X Y Z ≫ F.1 ≫ tripleIncl X' Y' Z'

/-- A coupon before the projection. -/
@[reassoc]
theorem strandCoupon_proj (f : X ⊗ Y ⟶ X' ⊗ Y') :
    strandCoupon f ≫ pairProj X' Y' = pairProj X Y ≫ f.1 := by
  simp only [strandCoupon, Category.assoc]
  rw [pairIncl_proj]
  exact congrArg _ (Category.comp_id _)

/-- A morphism of the first two of three objects. -/
@[reassoc]
theorem tripleProj_whiskerRight (f : X ⊗ Y ⟶ X' ⊗ Y') (Z : D.CrossingObject) :
    tripleProj X Y Z ≫ (f ▷ Z).1 = strandCoupon f ▷ Z.X ≫ tripleProj X' Y' Z := by
  rw [tripleProj, tripleProj, Category.assoc, pairProj_whiskerRight, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, strandCoupon_proj]

/-- The projection onto a product that is bracketed to the right. -/
@[reassoc]
theorem tripleProj_associator (X Y Z : D.CrossingObject) :
    tripleProj X Y Z ≫ (α_ X Y Z).hom.1 =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ pairProj X (Y ⊗ Z) := by
  rw [tripleProj, Category.assoc, pairProj_associator]

/-- A morphism of the last two of three objects. -/
@[reassoc]
theorem tripleProj_whiskerLeft (X : D.CrossingObject) (f : Y ⊗ Z ⟶ Y' ⊗ Z') :
    tripleProj X Y Z ≫ ((α_ X Y Z).hom ≫ X ◁ f ≫ (α_ X Y' Z').inv).1 =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ strandCoupon f ≫ (α_ X.X Y'.X Z'.X).inv ≫
        tripleProj X Y' Z' := by
  have h : (α_ X Y' Z').hom.1 ≫ (α_ X Y' Z').inv.1 = 𝟙 _ :=
    congrArg Subtype.val (α_ X Y' Z').hom_inv_id
  have e : X.X ◁ pairProj Y' Z' ≫ pairProj X (Y' ⊗ Z') ≫ (α_ X Y' Z').inv.1 =
      (α_ X.X Y'.X Z'.X).inv ≫ tripleProj X Y' Z' := by
    rw [← cancel_epi (α_ X.X Y'.X Z'.X).hom, ← reassoc_of% tripleProj_associator X Y' Z', h]
    simp
  rw [comp_fst, comp_fst, tripleProj_associator_assoc, pairProj_whiskerLeft_assoc,
    ← whiskerLeft_comp_assoc, ← strandCoupon_proj, MonoidalCategory.whiskerLeft_comp_assoc, e]

/-- The contractions between three strands. -/
theorem tripleProj_incl (X Y Z : D.CrossingObject) :
    tripleProj X Y Z ≫ tripleIncl X Y Z =
      contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ Z.X := by
  have e := contraction_natural (f := pairProj X Y) (g := 𝟙 Z.X)
    (r := actSecondRight Y.bimodule.actRight X.X) (r' := (pairObject X Y).bimodule.actRight)
    (l := Z.bimodule.actLeft) (l' := Z.bimodule.actLeft) (pairProj_right X Y) (by simp)
  rw [tensorHom_id] at e
  have e' : pairProj (X ⊗ Y) Z ≫ pairIncl (X ⊗ Y) Z =
      contraction (pairObject X Y).bimodule.actRight Z.bimodule.actLeft := pairProj_incl _ _
  rw [tripleProj, tripleIncl, Category.assoc, reassoc_of% e', reassoc_of% e, ← comp_whiskerRight,
    pairProj_incl]

/-- A coupon of the first two strands passes a contraction with the third. -/
theorem strandCoupon_whiskerRight_contraction (f : X ⊗ Y ⟶ X' ⊗ Y') (Z : D.CrossingObject) :
    strandCoupon f ▷ Z.X ≫
        contraction (actSecondRight Y'.bimodule.actRight X'.X) Z.bimodule.actLeft =
      contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft ≫
        strandCoupon f ▷ Z.X := by
  have e := contraction_natural (g := 𝟙 Z.X) (l := Z.bimodule.actLeft) (l' := Z.bimodule.actLeft)
    (strandCoupon_right f) (by simp)
  rwa [tensorHom_id] at e

/-- A coupon of the last two strands passes a contraction with the first. -/
theorem whiskerLeft_strandCoupon_contraction (X : D.CrossingObject) (f : Y ⊗ Z ⟶ Y' ⊗ Z') :
    X.X ◁ strandCoupon f ≫ (α_ X.X Y'.X Z'.X).inv ≫
        contraction X.bimodule.actRight Y'.bimodule.actLeft ▷ Z'.X =
      (α_ X.X Y.X Z.X).inv ≫ contraction X.bimodule.actRight Y.bimodule.actLeft ▷ Z.X ≫
        (α_ X.X Y.X Z.X).hom ≫ X.X ◁ strandCoupon f ≫ (α_ X.X Y'.X Z'.X).inv := by
  have e := contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
    (r' := X.bimodule.actRight) (by simp) (strandCoupon_left f)
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← cancel_mono (α_ X.X Y'.X Z'.X).hom]
  simpa using e

/-- **Three coupons of neighbours**, the middle one of the last two strands. -/
theorem tripleCoupon_outer (f₁ : X ⊗ Y ⟶ X' ⊗ Y') (f₂ : Y' ⊗ Z ⟶ Y'' ⊗ Z')
    (f₃ : X' ⊗ Y'' ⟶ X'' ⊗ Z'') :
    tripleCoupon (f₁ ▷ Z ≫ ((α_ X' Y' Z).hom ≫ X' ◁ f₂ ≫ (α_ X' Y'' Z').inv) ≫ f₃ ▷ Z') =
      strandCoupon f₁ ▷ Z.X ≫ (α_ X'.X Y'.X Z.X).hom ≫ X'.X ◁ strandCoupon f₂ ≫
        (α_ X'.X Y''.X Z'.X).inv ≫ strandCoupon f₃ ▷ Z'.X := by
  have e : X'.X ◁ strandCoupon f₂ ≫ (α_ X'.X Y''.X Z'.X).inv ≫
      contraction (actSecondRight Y''.bimodule.actRight X'.X) Z'.bimodule.actLeft =
      X'.X ◁ strandCoupon f₂ ≫ (α_ X'.X Y''.X Z'.X).inv := by
    rw [contraction_actSecondRight, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      strandCoupon_contraction]
  rw [tripleCoupon, comp_fst, comp_fst (_ ≫ _), Category.assoc, Category.assoc,
    tripleProj_whiskerRight_assoc, tripleProj_whiskerLeft_assoc, tripleProj_whiskerRight_assoc,
    tripleProj_incl, reassoc_of% strandCoupon_whiskerRight_contraction f₃ Z', reassoc_of% e,
    ← comp_whiskerRight, strandCoupon_contraction]

/-- **Three coupons of neighbours**, the middle one of the first two strands. -/
theorem tripleCoupon_inner (f₁ : Y ⊗ Z ⟶ Y' ⊗ Z') (f₂ : X ⊗ Y' ⟶ X' ⊗ Y'')
    (f₃ : Y'' ⊗ Z' ⟶ X'' ⊗ Z'') :
    tripleCoupon (((α_ X Y Z).hom ≫ X ◁ f₁ ≫ (α_ X Y' Z').inv) ≫ f₂ ▷ Z' ≫
        (α_ X' Y'' Z').hom ≫ X' ◁ f₃ ≫ (α_ X' X'' Z'').inv) =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ strandCoupon f₁ ≫ (α_ X.X Y'.X Z'.X).inv ≫
        strandCoupon f₂ ▷ Z'.X ≫ (α_ X'.X Y''.X Z'.X).hom ≫ X'.X ◁ strandCoupon f₃ ≫
          (α_ X'.X X''.X Z''.X).inv := by
  have e : X'.X ◁ strandCoupon f₃ ≫ (α_ X'.X X''.X Z''.X).inv ≫
      contraction (actSecondRight X''.bimodule.actRight X'.X) Z''.bimodule.actLeft =
      X'.X ◁ strandCoupon f₃ ≫ (α_ X'.X X''.X Z''.X).inv := by
    rw [contraction_actSecondRight, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      strandCoupon_contraction]
  rw [tripleCoupon, comp_fst, comp_fst (f₂ ▷ Z'), Category.assoc, Category.assoc,
    tripleProj_whiskerLeft_assoc, tripleProj_whiskerRight_assoc, tripleProj_whiskerLeft_assoc,
    tripleProj_incl, reassoc_of% e, whiskerLeft_strandCoupon_contraction, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, strandCoupon_contraction]

/-- A coupon of the first two strands before a coupon of three. -/
theorem tripleCoupon_whiskerRight_comp (f : X ⊗ Y ⟶ X' ⊗ Y')
    (F : (X' ⊗ Y') ⊗ Z ⟶ (X'' ⊗ Y'') ⊗ Z'') :
    tripleCoupon (f ▷ Z ≫ F) = strandCoupon f ▷ Z.X ≫ tripleCoupon F := by
  rw [tripleCoupon, comp_fst, Category.assoc, tripleProj_whiskerRight_assoc, tripleCoupon]

/-- A coupon of the last two strands before a coupon of three. -/
theorem tripleCoupon_whiskerLeft_comp (f : Y ⊗ Z ⟶ Y' ⊗ Z')
    (F : (X ⊗ Y') ⊗ Z' ⟶ (X'' ⊗ Y'') ⊗ Z'') :
    tripleCoupon (((α_ X Y Z).hom ≫ X ◁ f ≫ (α_ X Y' Z').inv) ≫ F) =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ strandCoupon f ≫ (α_ X.X Y'.X Z'.X).inv ≫ tripleCoupon F := by
  rw [tripleCoupon, comp_fst, Category.assoc, tripleProj_whiskerLeft_assoc, tripleCoupon]

/-- **Two coupons of neighbours**, the first of the first two strands. -/
theorem tripleCoupon_two (f₁ : X ⊗ Y ⟶ X' ⊗ Y') (f₂ : Y' ⊗ Z ⟶ Y'' ⊗ Z') :
    tripleCoupon (f₁ ▷ Z ≫ (α_ X' Y' Z).hom ≫ X' ◁ f₂ ≫ (α_ X' Y'' Z').inv) =
      strandCoupon f₁ ▷ Z.X ≫ (α_ X'.X Y'.X Z.X).hom ≫ X'.X ◁ strandCoupon f₂ ≫
        (α_ X'.X Y''.X Z'.X).inv := by
  have e : X'.X ◁ strandCoupon f₂ ≫ (α_ X'.X Y''.X Z'.X).inv ≫
      contraction (actSecondRight Y''.bimodule.actRight X'.X) Z'.bimodule.actLeft =
      X'.X ◁ strandCoupon f₂ ≫ (α_ X'.X Y''.X Z'.X).inv := by
    rw [contraction_actSecondRight, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      strandCoupon_contraction]
  rw [tripleCoupon, comp_fst, Category.assoc, tripleProj_whiskerRight_assoc,
    tripleProj_whiskerLeft_assoc, tripleProj_incl, reassoc_of% e,
    whiskerLeft_strandCoupon_contraction, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    strandCoupon_contraction]

/-- **Two coupons of neighbours**, the first of the last two strands. -/
theorem tripleCoupon_two_back (f₁ : Y ⊗ Z ⟶ Y' ⊗ Z') (f₂ : X ⊗ Y' ⟶ X' ⊗ Y'') :
    tripleCoupon (((α_ X Y Z).hom ≫ X ◁ f₁ ≫ (α_ X Y' Z').inv) ≫ f₂ ▷ Z') =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ strandCoupon f₁ ≫ (α_ X.X Y'.X Z'.X).inv ≫
        strandCoupon f₂ ▷ Z'.X := by
  have e : X.X ◁ strandCoupon f₁ ≫ (α_ X.X Y'.X Z'.X).inv ≫
      contraction (actSecondRight Y'.bimodule.actRight X.X) Z'.bimodule.actLeft =
      X.X ◁ strandCoupon f₁ ≫ (α_ X.X Y'.X Z'.X).inv := by
    rw [contraction_actSecondRight, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      strandCoupon_contraction]
  rw [tripleCoupon, comp_fst, Category.assoc, tripleProj_whiskerLeft_assoc,
    tripleProj_whiskerRight_assoc, tripleProj_incl,
    reassoc_of% strandCoupon_whiskerRight_contraction f₂ Z', reassoc_of% e, ← comp_whiskerRight,
    strandCoupon_contraction]

end FurtherTheorems.GeneralisedOrbifolds

end
