/-
A vertex of lines with strands of `C_A` and crossed bent legs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.ClosedVertex
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.CrossedStrands
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.StrandPass

/-!
# Closed vertices with strands

A vertex of lines with strands of `C_A` whose second input and second output are bent across each
other is a closed coupon of the strands beside a closed vertex.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.dualPass`, `dualPassBar`: the dual of a strand passes the dual
  line.
* `FurtherTheorems.GeneralisedOrbifolds.dualCrossing`: the duals of two strands cross.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.closeCrossed_vertex`: closed vertices with strands.
* `FurtherTheorems.GeneralisedOrbifolds.closeCrossed_vertex_above`, `closeCrossed_vertex_below`: a
  strand above or below a closed vertex is moved to the left of the lines.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject) (i : Fin 2)

section Coupons

variable {X Y} {P P₁ : C} {G : P ⊗ Y.X ⟶ P₁ ⊗ X.X}
  (hG : G ▷ D.A ≫ actSecondRight X.bimodule.actRight P₁ =
    actSecondRight Y.bimodule.actRight P ≫ G)

include hG

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The contraction of a line and the second strand passes a coupon of strands. -/
theorem whiskerRight_below :
    G ▷ D.T ⊗≫ P₁ ◁ X.below = 𝟙 _ ⊗≫ P ◁ Y.below ⊗≫ G ▷ D.T ⊗≫ 𝟙 (P₁ ⊗ (X.X ⊗ D.T)) := by
  have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
    hG (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at h
  calc
    _ = (G ▷ D.T ≫ (α_ P₁ X.X D.T).hom ≫ P₁ ◁ X.below ≫ (α_ P₁ X.X D.T).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- The second strand above a coupon beside a closed vertex passes the lines and back. -/
theorem coupon_pass_above :
    𝟙 (P ⊗ ((D.T ⊗ Y.X) ⊗ (D.Tᘁ : C))) ⊗≫ P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫
        (G ⊗ₘ closedVertex D i) ⊗≫ P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
          (P₁ ⊗ D.T) ◁ (passDualBar X i ≫ passDual X i) ⊗≫ P₁ ◁ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫
            𝟙 ((P₁ ⊗ X.X) ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 _ ⊗≫ P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) := by
  rw [MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫ G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫
        P₁ ◁ (𝟙 (X.X ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ X.X ◁ closedVertex D i ⊗≫
          X.sigma i ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ (passDualBar X i ≫ passDual X i)) ⊗≫
            P₁ ◁ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫ G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫
        P₁ ◁ (X.X ◁ closedVertex D i ⊗≫ (X.sigma i ≫ X.sigmaBar i) ▷ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [closedVertex_passDualBar]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ▷ D.T ⊗≫ P₁ ◁ X.below) ▷ (D.Tᘁ : C) ⊗≫
        P₁ ◁ X.X ◁ closedVertex D i ⊗≫ 𝟙 _ := by
      rw [X.sigma_sigmaBar i, below_closedVertex]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (Y.sigmaBar i.rev ≫ Y.below) ▷ (D.Tᘁ : C) ⊗≫ G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫
        P₁ ◁ X.X ◁ closedVertex D i ⊗≫ 𝟙 _ := by rw [whiskerRight_below hG]; monoidal
    _ = _ := by rw [Y.sigmaBar_below i.rev]; monoidal

/-- The second strand below a coupon beside a closed vertex passes the lines and back. -/
theorem coupon_pass_below :
    𝟙 ((P ⊗ Y.X) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ P ◁ Y.sigma i.rev ▷ (D.Tᘁ : C) ⊗≫
        (P ⊗ D.T) ◁ (passDualBar Y i.rev ≫ passDual Y i.rev) ⊗≫
          P ◁ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) ⊗≫
            P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (P₁ ⊗ ((D.T ⊗ X.X) ⊗ (D.Tᘁ : C))) =
      (G ⊗ₘ closedVertex D i) ⊗≫ P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
  have h := passDual_closedVertex Y i.rev
  rw [Fin.rev_rev] at h
  calc
    _ = 𝟙 _ ⊗≫ P ◁ Y.sigma i.rev ▷ (D.Tᘁ : C) ⊗≫
        P ◁ (D.T ◁ (passDualBar Y i.rev ≫ passDual Y i.rev) ⊗≫ Y.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫
          Y.X ◁ closedVertex D i ⊗≫ 𝟙 (Y.X ⊗ (D.T ⊗ (D.Tᘁ : C)))) ⊗≫
            G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (𝟙 (Y.X ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
          (Y.sigma i.rev ≫ Y.sigmaBar i.rev) ▷ (D.Tᘁ : C) ⊗≫
            Y.X ◁ closedVertex D i ⊗≫ 𝟙 ((Y.X ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫
              G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ Y.X ◁ closedVertex D i ⊗≫
        (𝟙 ((P ⊗ Y.X) ⊗ D.T) ⊗≫ P ◁ Y.below ⊗≫ G ▷ D.T ⊗≫ 𝟙 (P₁ ⊗ (X.X ⊗ D.T))) ▷ (D.Tᘁ : C) ⊗≫
          P₁ ◁ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [Y.sigma_sigmaBar i.rev, ← below_closedVertex]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ Y.X ◁ closedVertex D i ⊗≫ G ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫
          P₁ ◁ (X.below ≫ X.sigma i) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whiskerRight_below hG]; monoidal
    _ = _ := by rw [X.below_sigma i, MonoidalCategory.tensorHom_def']; monoidal

end Coupons

/-- The dual of a strand passes the dual line. -/
def dualPass : (D.Tᘁ : C) ⊗ (X.Xᘁ : C) ⟶ (X.Xᘁ : C) ⊗ (D.Tᘁ : C) := passDual X.dualObject i

/-- The dual of a strand passes the dual line back. -/
def dualPassBar : (X.Xᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (X.Xᘁ : C) := passDualBar X.dualObject i

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

/-- The duals of two strands cross each other. -/
def dualCrossing : (X.Xᘁ : C) ⊗ (Y.Xᘁ : C) ⟶ (Y.Xᘁ : C) ⊗ (X.Xᘁ : C) :=
  strandCoupon (crossLeftwards (decide (i = 0)) Y.dualObject X.dualObject).hom

variable {X Y} {P P₁ : C}

/-- **A vertex of lines with strands and crossed bent legs**: the strands meet on the left of the
closed vertex. -/
theorem closeCrossed_vertex (g : P ⊗ X.X ⟶ P₁ ⊗ Y.X) :
    closeCrossed (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))
        ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))).hom (nestedCapRight (strandCapRight Y) (lineCapRight D))
        (nestedCup (strandCup X) (lineCup D))
        (dressed (X.sigmaBar i) g (vertexAt D i) (Y.sigma i.rev)) =
      𝟙 _ ⊗≫ (P ⊗ D.T) ◁ dualPass Y i.rev ⊗≫ P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        (closeCrossed (dualCrossing X Y i) (strandCapRight Y) (strandCup X) g ⊗ₘ
          closedVertex D i) ⊗≫
        P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ (P₁ ⊗ D.T) ◁ dualPassBar X i ⊗≫ 𝟙 _ :=
  closeCrossed_dressed (decide (i = 0)) rfl (strandCup_sigmaBar X i) (strandCapRight_sigma Y i.rev)
    (closedVertex_in Y.dualObject i) (closedVertex_out X.dualObject i)
    (sigma_crossLeftwards_sigma X.dualObject Y.dualObject i)

variable {i} {g : P ⊗ X.X ⟶ P₁ ⊗ Y.X} {G : P ⊗ (Y.Xᘁ : C) ⟶ P₁ ⊗ (X.Xᘁ : C)}
  (hg : closeCrossed (dualCrossing X Y i) (strandCapRight Y) (strandCup X) g = G)
  (hG : G ▷ D.A ≫ actSecondRight X.dualObject.bimodule.actRight P₁ =
    actSecondRight Y.dualObject.bimodule.actRight P ≫ G)

include hg hG

/-- **A closed vertex with strands**, the second strand above it moved to the left of the lines. -/
theorem closeCrossed_vertex_above :
    closeCrossed (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))
        ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))).hom (nestedCapRight (strandCapRight Y) (lineCapRight D))
        (nestedCup (strandCup X) (lineCup D))
        (dressed (X.sigmaBar i) g (vertexAt D i) (Y.sigma i.rev)) ⊗≫
        (P₁ ⊗ D.T) ◁ dualPass X i ⊗≫ P₁ ◁ dualSigmaBar X i ▷ (D.Tᘁ : C) ⊗≫
          𝟙 ((P₁ ⊗ (X.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 _ ⊗≫ (P ⊗ D.T) ◁ dualPass Y i.rev ⊗≫ P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        (G ⊗ₘ closedVertex D i) := by
  have h : 𝟙 (P ⊗ ((D.T ⊗ (Y.Xᘁ : C)) ⊗ (D.Tᘁ : C))) ⊗≫
      P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) ⊗≫
        P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ (P₁ ⊗ D.T) ◁ (dualPassBar X i ≫ dualPass X i) ⊗≫
          P₁ ◁ dualSigmaBar X i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 ((P₁ ⊗ (X.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 _ ⊗≫ P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) :=
    coupon_pass_above (X := X.dualObject) (Y := Y.dualObject) i hG
  rw [closeCrossed_vertex, hg]
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ D.T) ◁ dualPass Y i.rev ⊗≫ (𝟙 (P ⊗ ((D.T ⊗ (Y.Xᘁ : C)) ⊗ (D.Tᘁ : C))) ⊗≫
      P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) ⊗≫
        P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ (P₁ ⊗ D.T) ◁ (dualPassBar X i ≫ dualPass X i) ⊗≫
          P₁ ◁ dualSigmaBar X i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 ((P₁ ⊗ (X.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C)))) := by
      monoidal
    _ = _ := by rw [h]; monoidal

/-- **A closed vertex with strands**, the second strand below it moved to the left of the lines. -/
theorem closeCrossed_vertex_below :
    𝟙 ((P ⊗ (Y.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ P ◁ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        (P ⊗ D.T) ◁ dualPassBar Y i.rev ⊗≫
        closeCrossed (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))
          ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))).hom (nestedCapRight (strandCapRight Y) (lineCapRight D))
          (nestedCup (strandCup X) (lineCup D))
          (dressed (X.sigmaBar i) g (vertexAt D i) (Y.sigma i.rev)) =
      (G ⊗ₘ closedVertex D i) ⊗≫ P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫
        (P₁ ⊗ D.T) ◁ dualPassBar X i ⊗≫ 𝟙 _ := by
  have h : 𝟙 ((P ⊗ (Y.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ P ◁ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        (P ⊗ D.T) ◁ (dualPassBar Y i.rev ≫ dualPass Y i.rev) ⊗≫
          P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) ⊗≫
            P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (P₁ ⊗ ((D.T ⊗ (X.Xᘁ : C)) ⊗ (D.Tᘁ : C))) =
      (G ⊗ₘ closedVertex D i) ⊗≫ P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ :=
    coupon_pass_below (X := X.dualObject) (Y := Y.dualObject) i hG
  rw [closeCrossed_vertex, hg]
  calc
    _ = (𝟙 ((P ⊗ (Y.Xᘁ : C)) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ P ◁ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        (P ⊗ D.T) ◁ (dualPassBar Y i.rev ≫ dualPass Y i.rev) ⊗≫
          P ◁ dualSigmaBar Y i.rev ▷ (D.Tᘁ : C) ⊗≫ (G ⊗ₘ closedVertex D i) ⊗≫
            P₁ ◁ dualSigma X i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (P₁ ⊗ ((D.T ⊗ (X.Xᘁ : C)) ⊗ (D.Tᘁ : C)))) ⊗≫
              (P₁ ⊗ D.T) ◁ dualPassBar X i ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

end FurtherTheorems.GeneralisedOrbifolds

end
