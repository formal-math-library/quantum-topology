/-
Vertices of lines with strands of `C_A` and bent legs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.ClosedCoupon
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.DualSlides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Turns

/-!
# Vertices with strands and bent legs

A vertex of two lines with strands of `C_A`, one input and one output of which are bent, is a bent
coupon of the strands beside the bent vertex of the lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.bendTop_vertex`, `bendBottom_vertex`: the two bends.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject) (i : Fin 2)

/-- The inverse weights of the turns of a strand and a line pass their crossing. -/
theorem strandTurn_inv_sigma :
    (strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv ≫ X.sigma i ≫ D.T ◁ (strandTurn X).hom =
      X.sigma i ≫ (lineWeight D).inv ▷ X.X := by
  rw [← cancel_mono ((lineWeight D).hom ▷ X.X)]
  simp only [Category.assoc]
  rw [whisker_exchange, ← strandTurn_sigma, whisker_exchange_assoc]
  simp

/-- The cup of a line passes a strand. -/
theorem lineCup_passDual :
    𝟙 X.X ⊗≫ X.X ◁ lineCup D ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (X.X ⊗ (D.Tᘁ : C))) =
      𝟙 X.X ⊗≫ lineCup D ▷ X.X ⊗≫ D.T ◁ passDual X i := by
  have h := cup_bendCrossing (D := D) (X.sigma i)
  have e : (strandTurn X).inv ▷ D.T ≫ X.sigma i ≫ (lineWeight D).hom ▷ X.X ≫
      D.T ◁ (strandTurn X).hom = X.X ◁ (lineWeight D).hom ≫ X.sigma i := by
    rw [← strandTurn_sigma]; simp
  rw [passDual_eq, lineCup]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (X.X ◁ (lineWeight D).hom ≫ X.sigma i) ▷ (D.Tᘁ : C) ⊗≫
        𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T (D.Tᘁ : C) ≫ (strandTurn X).inv ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        X.sigma i ▷ (D.Tᘁ : C) ⊗≫ (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫
          D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) := by rw [← e]; monoidal
    _ = (strandTurn X).inv ⊗≫ ((ρ_ X.X).inv ≫ X.X ◁ η_ D.T (D.Tᘁ : C) ≫
        (α_ X.X D.T (D.Tᘁ : C)).inv ≫ X.sigma i ▷ (D.Tᘁ : C) ≫ (α_ D.T X.X (D.Tᘁ : C)).hom) ⊗≫
          (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫ D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (strandTurn X).inv ≫ η_ D.T (D.Tᘁ : C) ▷ X.X) ⊗≫
        (D.T ◁ D.bendCrossing (X.sigma i) ≫ (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C))) ⊗≫
          D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ η_ D.T (D.Tᘁ : C) ▷ X.X ⊗≫ (D.T ◁ ((D.Tᘁ : C) ◁ (strandTurn X).inv) ≫
        (lineWeight D).hom ▷ ((D.Tᘁ : C) ⊗ X.X)) ⊗≫ D.T ◁ D.bendCrossing (X.sigma i) ⊗≫
          D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The cap of a line passes a strand. -/
theorem passDual_lineCap :
    𝟙 ((D.Tᘁ : C) ⊗ (X.X ⊗ D.T)) ⊗≫ (D.Tᘁ : C) ◁ X.sigma i ⊗≫ lineCap D ▷ X.X ⊗≫ 𝟙 X.X =
      𝟙 ((D.Tᘁ : C) ⊗ (X.X ⊗ D.T)) ⊗≫ passDual X i ▷ D.T ⊗≫ X.X ◁ lineCap D ⊗≫ 𝟙 X.X := by
  have h := transpose_evaluation (X := D.T) (S := (D.Tᘁ : C)) (X.sigma i)
  rw [← bendCrossing_eq_transpose] at h
  rw [passDual_eq, lineCap]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (strandTurn X).inv ▷ D.T ⊗≫ D.bendCrossing (X.sigma i) ▷ D.T ⊗≫
        ((strandTurn X).hom ▷ ((D.Tᘁ : C) ⊗ D.T) ≫
          X.X ◁ ((D.Tᘁ : C) ◁ (lineWeight D).inv ≫ ε_ D.T (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (strandTurn X).inv ▷ D.T ⊗≫ (D.bendCrossing (X.sigma i) ▷ D.T ≫
        (X.X ⊗ (D.Tᘁ : C)) ◁ (lineWeight D).inv) ⊗≫ X.X ◁ ε_ D.T (D.Tᘁ : C) ⊗≫
          (strandTurn X).hom := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (strandTurn X).inv ▷ D.T ⊗≫
        (D.Tᘁ : C) ◁ (X.X ◁ (lineWeight D).inv) ⊗≫ (D.bendCrossing (X.sigma i) ▷ D.T ≫
          (α_ X.X (D.Tᘁ : C) D.T).hom ≫ X.X ◁ ε_ D.T (D.Tᘁ : C)) ⊗≫ (strandTurn X).hom := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ ((strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv ≫
        X.sigma i) ⊗≫ (ε_ D.T (D.Tᘁ : C) ▷ X.X ≫ 𝟙_ C ◁ (strandTurn X).hom) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ ((strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv ≫
        X.sigma i ≫ D.T ◁ (strandTurn X).hom) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ X.X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [strandTurn_inv_sigma]; monoidal

/-- The cup of a strand turns the coaction on its right into that on the left of its dual. -/
theorem strandCup_coLeft :
    strandCup X ≫ X.X ◁ coLeft (dualActRight θ X.bimodule.actRight) =
      strandCup X ≫ coRight X.bimodule.actRight ▷ (X.Xᘁ : C) ≫ (α_ X.X D.A (X.Xᘁ : C)).hom := by
  have hK : (strandTurn X).hom ≫ coRight X.bimodule.actRight =
      coRight X.bimodule.actRight ≫ (strandTurn X).hom ▷ D.A :=
    coRight_natural (strandTurn_right X)
  change (η_ X.X (X.Xᘁ : C) ≫ (strandTurn X).hom ▷ (X.Xᘁ : C)) ≫ _ =
    (η_ X.X (X.Xᘁ : C) ≫ (strandTurn X).hom ▷ (X.Xᘁ : C)) ≫ _
  rw [← bendOutput_coRight D.isRibbon D.symmetric, Category.assoc, ← whisker_exchange,
    reassoc_of% coevaluation_bendOutput, Category.assoc, ← comp_whiskerRight_assoc, hK]
  simp

/-- The cup of a line turns the right action on its dual into the left action. -/
theorem lineCup_dualActLeft :
    lineCup D ▷ D.A ≫ (α_ D.T (D.Tᘁ : C) D.A).hom ≫ D.T ◁ dualActLeft D.bimodule.actLeft =
      (λ_ D.A).hom ≫ (ρ_ D.A).inv ≫ D.A ◁ lineCup D ≫ (α_ D.A D.T (D.Tᘁ : C)).inv ≫
        D.bimodule.actLeft ▷ (D.Tᘁ : C) := by
  have h := coevaluation_dualActLeft D.bimodule.actLeft
  have hw : D.A ◁ (lineWeight D).hom ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (lineWeight D).hom := isLineMap_lineWeight.left
  rw [lineCup]
  calc
    _ = η_ D.T (D.Tᘁ : C) ▷ D.A ≫ (α_ D.T (D.Tᘁ : C) D.A).hom ≫
        ((lineWeight D).hom ▷ ((D.Tᘁ : C) ⊗ D.A) ≫ D.T ◁ dualActLeft D.bimodule.actLeft) := by
      simp
    _ = _ := by
      rw [← whisker_exchange, reassoc_of% h, ← comp_whiskerRight, ← hw]
      simp

/-- The region between a strand and a line with a cup above both. -/
theorem nestedCup_contraction :
    𝟙 (𝟙_ C) ⊗≫ strandCup X ⊗≫ X.X ◁ lineCup D ▷ (X.Xᘁ : C) ⊗≫ (X.X ⊗ D.T) ◁
        contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ X.bimodule.actRight) ⊗≫
          𝟙 (X.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)))) =
      𝟙 (𝟙_ C) ⊗≫ strandCup X ⊗≫ X.X ◁ lineCup D ▷ (X.Xᘁ : C) ⊗≫
        X.below ▷ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) ⊗≫
          𝟙 (X.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)))) := by
  let cl := coLeft (dualActRight θ X.bimodule.actRight)
  let cr := coRight X.bimodule.actRight
  let m := dualActLeft D.bimodule.actLeft
  have h := strandCup_coLeft X
  have h' := lineCup_dualActLeft (D := D)
  have hb : X.below = cr ▷ D.T ≫ (α_ X.X D.A D.T).hom ≫ X.X ◁ D.bimodule.actLeft :=
    (coRight_contraction _ _).symm
  calc
    _ = 𝟙 _ ⊗≫ strandCup X ⊗≫ X.X ◁ (lineCup D ▷ (X.Xᘁ : C) ≫ (D.T ⊗ (D.Tᘁ : C)) ◁ cl) ⊗≫
        (X.X ⊗ D.T) ◁ m ▷ (X.Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← coLeft_contraction]; monoidal
    _ = 𝟙 _ ⊗≫ (strandCup X ≫ X.X ◁ cl) ⊗≫ X.X ◁ (lineCup D ▷ D.A ≫
        (α_ D.T (D.Tᘁ : C) D.A).hom ≫ D.T ◁ m) ▷ (X.Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ strandCup X ⊗≫ (cr ▷ 𝟙_ C ≫ (X.X ⊗ D.A) ◁ lineCup D) ▷ (X.Xᘁ : C) ⊗≫
        X.X ◁ D.bimodule.actLeft ▷ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [h, h']; monoidal
    _ = _ := by
      rw [← whisker_exchange, hb]; monoidal

/-- The cap of a line on the right passes a strand. -/
theorem sigmaBar_lineCapRight :
    𝟙 (D.T ⊗ (X.X ⊗ (D.Tᘁ : C))) ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ lineCapRight D ⊗≫ 𝟙 X.X =
      𝟙 (D.T ⊗ (X.X ⊗ (D.Tᘁ : C))) ⊗≫ D.T ◁ passDualBar X i ⊗≫ lineCapRight D ▷ X.X ⊗≫ 𝟙 X.X := by
  have h := cap_bendCrossingBar (D := D) (X.sigmaBar i)
  have e : X.sigmaBar i ≫ X.X ◁ (lineWeight D).hom = (lineWeight D).hom ▷ X.X ≫
      D.T ◁ (strandTurn X).hom ≫ X.sigmaBar i ≫ (strandTurn X).inv ▷ D.T := by
    rw [← reassoc_of% strandTurn_sigmaBar, whisker_exchange]; simp
  rw [passDualBar_eq, lineCapRight]
  calc
    _ = 𝟙 _ ⊗≫ (X.sigmaBar i ≫ X.X ◁ (lineWeight D).hom) ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫ D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) ⊗≫
        X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ ((strandTurn X).inv ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
          X.X ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫ D.T ◁ (strandTurn X).hom ▷ (D.Tᘁ : C) ⊗≫
        (X.sigmaBar i ▷ (D.Tᘁ : C) ≫ (α_ X.X D.T (D.Tᘁ : C)).hom ≫
          X.X ◁ evaluationTwisted θ D.T) ⊗≫ (strandTurn X).inv := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫ D.T ◁ ((strandTurn X).hom ▷ (D.Tᘁ : C) ≫
        D.bendCrossingBar (X.sigmaBar i)) ⊗≫ (evaluationTwisted θ D.T ▷ X.X ≫
          𝟙_ C ◁ (strandTurn X).inv) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ((lineWeight D).hom ▷ (X.X ⊗ (D.Tᘁ : C)) ≫ D.T ◁ ((strandTurn X).hom ▷ (D.Tᘁ : C) ≫
        D.bendCrossingBar (X.sigmaBar i) ≫ (D.Tᘁ : C) ◁ (strandTurn X).inv)) ⊗≫
          evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A cup on the right under a crossing back is one beside the bent crossing back. -/
theorem coevaluationTwisted_bendCrossingBar {Z : C} (t : D.T ⊗ Z ⟶ Z ⊗ D.T) :
    𝟙 Z ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ Z ⊗≫ (D.Tᘁ : C) ◁ t ⊗≫
        𝟙 ((D.Tᘁ : C) ⊗ (Z ⊗ D.T)) =
      𝟙 Z ⊗≫ Z ◁ TensorCat.coevaluationTwisted θ D.T ⊗≫ D.bendCrossingBar t ▷ D.T ⊗≫
        𝟙 ((D.Tᘁ : C) ⊗ (Z ⊗ D.T)) := by
  unfold bendCrossingBar
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (Z ◁ TensorCat.coevaluationTwisted θ D.T) ≫
          TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ ((D.Tᘁ : C) ⊗ D.T))) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ Z ⊗≫ (D.Tᘁ : C) ◁
        ((D.T ⊗ Z) ◁ TensorCat.coevaluationTwisted θ D.T ≫ t ▷ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ Z ⊗≫ (D.Tᘁ : C) ◁ t ⊗≫
        ((D.Tᘁ : C) ⊗ Z) ◁ (D.T ◁ TensorCat.coevaluationTwisted θ D.T ≫
          (α_ D.T (D.Tᘁ : C) D.T).inv ≫ evaluationTwisted θ D.T ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag D.isRibbon]; monoidal

/-- The cup of a line on the right passes a strand. -/
theorem lineCupRight_sigmaBar :
    𝟙 X.X ⊗≫ lineCupRight D ▷ X.X ⊗≫ (D.Tᘁ : C) ◁ X.sigmaBar i ⊗≫
        𝟙 ((D.Tᘁ : C) ⊗ (X.X ⊗ D.T)) =
      𝟙 X.X ⊗≫ X.X ◁ lineCupRight D ⊗≫ passDualBar X i ▷ D.T ⊗≫
        𝟙 ((D.Tᘁ : C) ⊗ (X.X ⊗ D.T)) := by
  have h := coevaluationTwisted_bendCrossingBar (D := D) (X.sigmaBar i)
  have e : D.T ◁ (strandTurn X).hom ≫ X.sigmaBar i ≫ (strandTurn X).inv ▷ D.T ≫
      X.X ◁ (lineWeight D).inv = (lineWeight D).inv ▷ X.X ≫ X.sigmaBar i := by
    rw [← cancel_epi ((lineWeight D).hom ▷ X.X), ← reassoc_of% strandTurn_sigmaBar,
      whisker_exchange_assoc]
    simp
  rw [passDualBar_eq, lineCupRight]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ TensorCat.coevaluationTwisted θ D.T ⊗≫
        ((X.X ⊗ (D.Tᘁ : C)) ◁ (lineWeight D).inv ≫ ((strandTurn X).hom ▷ (D.Tᘁ : C) ≫
          D.bendCrossingBar (X.sigmaBar i) ≫ (D.Tᘁ : C) ◁ (strandTurn X).inv) ▷ D.T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ TensorCat.coevaluationTwisted θ D.T ≫
          (strandTurn X).hom ▷ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ D.bendCrossingBar (X.sigmaBar i) ▷ D.T ⊗≫
          (D.Tᘁ : C) ◁ ((strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv) := by
      rw [whisker_exchange]; monoidal
    _ = (strandTurn X).hom ⊗≫ (𝟙 X.X ⊗≫ X.X ◁ TensorCat.coevaluationTwisted θ D.T ⊗≫
        D.bendCrossingBar (X.sigmaBar i) ▷ D.T ⊗≫ 𝟙 ((D.Tᘁ : C) ⊗ (X.X ⊗ D.T))) ⊗≫
          (D.Tᘁ : C) ◁ ((strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (strandTurn X).hom ≫ TensorCat.coevaluationTwisted θ D.T ▷ X.X) ⊗≫
        (D.Tᘁ : C) ◁ (X.sigmaBar i ≫ (strandTurn X).inv ▷ D.T ≫ X.X ◁ (lineWeight D).inv) := by
      rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ X.X ⊗≫ (D.Tᘁ : C) ◁
        (D.T ◁ (strandTurn X).hom ≫ X.sigmaBar i ≫ (strandTurn X).inv ▷ D.T ≫
          X.X ◁ (lineWeight D).inv) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [e]; monoidal

/-- The cap of a strand on the right turns the left action on its dual into the right action. -/
theorem strandCapRight_dualActRight :
    X.X ◁ dualActRight θ X.bimodule.actRight ≫ strandCapRight X =
      (α_ X.X D.A (X.Xᘁ : C)).inv ≫ X.bimodule.actRight ▷ (X.Xᘁ : C) ≫ strandCapRight X := by
  have h := dualActRight_evaluationTwisted D.isRibbon X.bimodule.actRight
  have hK := strandTurn_right X
  change _ ≫ (strandTurn X).hom ▷ (X.Xᘁ : C) ≫ evaluationTwisted θ X.X =
    _ ≫ _ ≫ (strandTurn X).hom ▷ (X.Xᘁ : C) ≫ evaluationTwisted θ X.X
  rw [whisker_exchange_assoc, h, ← comp_whiskerRight_assoc, ← hK]
  simp

/-- The cap of a line on the right turns the coaction on its dual into that on the line. -/
theorem lineCapRight_coRight :
    D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.T (D.Tᘁ : C) D.A).inv ≫
        lineCapRight D ▷ D.A =
      coLeft D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫ (α_ D.A D.T (D.Tᘁ : C)).hom ≫
        D.A ◁ lineCapRight D ≫ (ρ_ D.A).hom ≫ (λ_ D.A).inv := by
  have h := bendInput_evaluationTwisted D.isRibbon (coLeft D.bimodule.actLeft)
  have hw : (lineWeight D).hom ≫ coLeft D.bimodule.actLeft =
      coLeft D.bimodule.actLeft ≫ D.A ◁ (lineWeight D).hom :=
    coLeft_natural isLineMap_lineWeight.left
  rw [← bendInput_coLeft D.isRibbon D.symmetric, lineCapRight, comp_whiskerRight,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, h, ← comp_whiskerRight_assoc,
    hw]
  simp

/-- The region between a strand and a line with a cap below both. -/
theorem contraction_nestedCap :
    𝟙 (X.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)))) ⊗≫ (X.X ⊗ D.T) ◁
        contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ X.bimodule.actRight) ⊗≫
          X.X ◁ lineCapRight D ▷ (X.Xᘁ : C) ⊗≫ strandCapRight X ⊗≫ 𝟙 (𝟙_ C) =
      𝟙 (X.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)))) ⊗≫ X.below ▷ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) ⊗≫
        X.X ◁ lineCapRight D ▷ (X.Xᘁ : C) ⊗≫ strandCapRight X ⊗≫ 𝟙 (𝟙_ C) := by
  let cl := coLeft D.bimodule.actLeft
  let cr := coRight (dualActLeft D.bimodule.actLeft)
  let m := dualActRight θ X.bimodule.actRight
  have h := strandCapRight_dualActRight X
  have h' := lineCapRight_coRight (D := D)
  have hb : X.below = X.X ◁ cl ≫ (α_ X.X D.A D.T).inv ≫ X.bimodule.actRight ▷ D.T :=
    (coLeft_contraction _ _).symm
  calc
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.T) ◁ cr ▷ (X.Xᘁ : C) ⊗≫
        X.X ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ m ≫ lineCapRight D ▷ (X.Xᘁ : C)) ⊗≫ strandCapRight X ⊗≫
          𝟙 _ := by
      rw [← coRight_contraction]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (D.T ◁ cr ≫ (α_ D.T (D.Tᘁ : C) D.A).inv ≫ lineCapRight D ▷ D.A) ▷
        (X.Xᘁ : C) ⊗≫ (X.X ◁ m ≫ strandCapRight X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ cl ▷ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) ⊗≫
        ((X.X ⊗ D.A) ◁ lineCapRight D ≫ X.bimodule.actRight ▷ 𝟙_ C) ▷ (X.Xᘁ : C) ⊗≫
          strandCapRight X ⊗≫ 𝟙 _ := by
      rw [h, h']; monoidal
    _ = _ := by
      rw [whisker_exchange, hb]; monoidal

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {X} {Y X' Y' : D.CrossingObject}

/-- **A vertex with strands and bent legs.** -/
theorem bendTop_vertex (f : X ⊗ Y ⟶ X' ⊗ Y') :
    bendTop (nestedCap (strandCap X') (lineCap D)) (nestedCup (strandCup Y) (lineCup D))
        (dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev)) =
      𝟙 _ ⊗≫ dualPass X' i.rev ▷ (X.X ⊗ D.T) ⊗≫ (X'.Xᘁ : C) ◁ passDual X i.rev ▷ D.T ⊗≫
        (bendTop (strandCap X') (strandCup Y) (strandCoupon f) ⊗ₘ
          bendTop (lineCap D) (lineCup D) (vertexAt D i)) ⊗≫
        Y'.X ◁ dualSigma Y i ▷ (D.Tᘁ : C) ⊗≫ (Y'.X ⊗ D.T) ◁ dualPassBar Y i.rev ⊗≫ 𝟙 _ := by
  have h₂ : 𝟙 (D.T ⊗ (Y.X ⊗ D.T)) ⊗≫ D.T ◁ Y.below ⊗≫ Y.sigmaBar i ▷ D.T ⊗≫
      Y.X ◁ vertexAt D i ⊗≫ 𝟙 (Y.X ⊗ (D.T ⊗ D.T)) =
        𝟙 (D.T ⊗ (Y.X ⊗ D.T)) ⊗≫ Y.sigmaBar i ▷ D.T ⊗≫ Y.X ◁ vertexAt D i ⊗≫
          𝟙 (Y.X ⊗ (D.T ⊗ D.T)) := by
    have e := Y.below_sigmaBar_pass i
    calc
      _ = 𝟙 _ ⊗≫ (D.T ◁ Y.below ≫ (α_ D.T Y.X D.T).inv ≫ Y.sigmaBar i ▷ D.T ≫
          (α_ Y.X D.T D.T).hom) ⊗≫ Y.X ◁ vertexAt D i ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y.sigmaBar i ▷ D.T ⊗≫
          Y.X ◁ (contraction (D.actAt i) D.bimodule.actLeft ≫ vertexAt D i) ⊗≫ 𝟙 _ := by
        rw [e]; monoidal
      _ = _ := by rw [contraction_vertexAt]
  have h₃ : 𝟙 (Y.Xᘁ : C) ⊗≫ (Y.Xᘁ : C) ◁ lineCup D ⊗≫ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
      D.T ◁ dualPassBar Y i.rev ⊗≫ 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))) =
        𝟙 (Y.Xᘁ : C) ⊗≫ lineCup D ▷ (Y.Xᘁ : C) ⊗≫
          D.T ◁ contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ Y.bimodule.actRight) ⊗≫
            𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))) := by
    have e : 𝟙 (Y.Xᘁ : C) ⊗≫ (Y.Xᘁ : C) ◁ lineCup D ⊗≫ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
        𝟙 (D.T ⊗ ((Y.Xᘁ : C) ⊗ (D.Tᘁ : C))) =
          𝟙 (Y.Xᘁ : C) ⊗≫ lineCup D ▷ (Y.Xᘁ : C) ⊗≫ D.T ◁ dualPass Y i.rev :=
      lineCup_passDual Y.dualObject i.rev
    have e' : dualPass Y i.rev ≫ dualPassBar Y i.rev =
        contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ Y.bimodule.actRight) :=
      passDual_passDualBar Y.dualObject i.rev
    calc
      _ = (𝟙 (Y.Xᘁ : C) ⊗≫ (Y.Xᘁ : C) ◁ lineCup D ⊗≫ dualSigma Y i.rev ▷ (D.Tᘁ : C) ⊗≫
          𝟙 (D.T ⊗ ((Y.Xᘁ : C) ⊗ (D.Tᘁ : C)))) ⊗≫ D.T ◁ dualPassBar Y i.rev ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [e, ← e']; monoidal
  have h₅ : 𝟙 ((Y.Xᘁ : C) ⊗ (D.T ⊗ D.T)) ⊗≫ dualSigma Y i ▷ D.T ⊗≫ D.T ◁ dualSigma Y i.rev ⊗≫
      vertexAt D i ▷ (Y.Xᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (Y.Xᘁ : C))) =
        𝟙 ((Y.Xᘁ : C) ⊗ (D.T ⊗ D.T)) ⊗≫ (Y.Xᘁ : C) ◁ vertexAt D i ⊗≫
          dualSigma Y i.rev ▷ D.T ⊗≫ D.T ◁ dualSigma Y i ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (Y.Xᘁ : C))) := by
    have e : dblCross (dualSigma Y i) (dualSigma Y i.rev) ≫ vertexAt D i ▷ (Y.Xᘁ : C) =
        (Y.Xᘁ : C) ◁ vertexAt D i ≫ dblCross (dualSigma Y i.rev) (dualSigma Y i) := by
      have h := sigma_vertexAt Y.dualObject i.rev
      rw [Fin.rev_rev] at h
      exact h
    exact Eq.trans (by simp only [dblCross]; monoidal)
      ((congrArg (fun z => z ≫ (α_ D.T D.T (Y.Xᘁ : C)).hom) e).trans
        (by simp only [dblCross]; monoidal))
  have h₈ : 𝟙 ((D.Tᘁ : C) ⊗ ((X'.Xᘁ : C) ⊗ X.X)) ⊗≫
      (D.Tᘁ : C) ◁ bendTop (strandCap X') (strandCup Y) (strandCoupon f) ⊗≫
        passDual Y' i.rev ▷ (Y.Xᘁ : C) ⊗≫ Y'.X ◁ dualPass Y i.rev ⊗≫
          𝟙 (Y'.X ⊗ ((Y.Xᘁ : C) ⊗ (D.Tᘁ : C))) =
      𝟙 ((D.Tᘁ : C) ⊗ ((X'.Xᘁ : C) ⊗ X.X)) ⊗≫ dualPass X' i.rev ▷ X.X ⊗≫
        (X'.Xᘁ : C) ◁ passDual X i.rev ⊗≫
          bendTop (strandCap X') (strandCup Y) (strandCoupon f) ▷ (D.Tᘁ : C) ⊗≫
            𝟙 (Y'.X ⊗ ((Y.Xᘁ : C) ⊗ (D.Tᘁ : C))) := by
    have e : (D.Tᘁ : C) ◁ bendTop (strandCap X') (strandCup Y) (strandCoupon f) ≫
        crossPairBar (passDual Y' i.rev) (dualPass Y i.rev) =
          crossPairBar (dualPass X' i.rev) (passDual X i.rev) ≫
            bendTop (strandCap X') (strandCup Y) (strandCoupon f) ▷ (D.Tᘁ : C) := by
      rw [← strandCoupon_bendTop f]
      exact strandCoupon_passDual (bendTop (ε_ X' (X'ᘁ : D.CrossingObject))
        (η_ Y (Yᘁ : D.CrossingObject)) f) i.rev
    exact Eq.trans (by simp only [crossPairBar]; monoidal)
      ((congrArg (fun z => z ≫ (α_ Y'.X (Y.Xᘁ : C) (D.Tᘁ : C)).hom) e).trans
        (by simp only [crossPairBar]; monoidal))
  have h₄ : 𝟙 D.T ⊗≫ D.T ◁ strandCup Y ⊗≫ Y.sigmaBar i ▷ (Y.Xᘁ : C) ⊗≫
      𝟙 (Y.X ⊗ (D.T ⊗ (Y.Xᘁ : C))) =
        𝟙 D.T ⊗≫ strandCup Y ▷ D.T ⊗≫ Y.X ◁ dualSigma Y i ⊗≫ 𝟙 (Y.X ⊗ (D.T ⊗ (Y.Xᘁ : C))) :=
    Eq.trans (by monoidal) ((congrArg (fun z => (ρ_ D.T).inv ≫ z) (strandCup_sigmaBar Y i)).trans
      (by monoidal))
  exact bendTop_dressed (nestedCup_contraction Y) h₂ h₃ h₄ h₅
    (passDual_lineCap Y' i.rev) (passDual_lineCap Y.dualObject i.rev) h₈

/-- **A vertex with strands and bent legs**, the other way up. -/
theorem bendBottom_vertex [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (f : X ⊗ Y ⟶ X' ⊗ Y') :
    bendBottom (nestedCapRight (strandCapRight Y') (lineCapRight D))
        (nestedCup (lineCupRight D) (strandCupRight X))
        (dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev)) =
      𝟙 _ ⊗≫ (Y.X ⊗ D.T) ◁ dualPass Y' i ⊗≫ Y.X ◁ dualSigmaBar Y' i.rev ▷ (D.Tᘁ : C) ⊗≫
        (bendBottom (strandCapRight Y') (strandCupRight X) (strandCoupon f) ⊗ₘ
          bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i)) ⊗≫
        (X.Xᘁ : C) ◁ passDualBar X' i ▷ D.T ⊗≫ dualPassBar X i ▷ (X'.X ⊗ D.T) ⊗≫ 𝟙 _ := by
  have h₂ : 𝟙 (Y'.X ⊗ (D.T ⊗ D.T)) ⊗≫ Y'.X ◁ vertexAt D i ⊗≫ Y'.sigma i.rev ▷ D.T ⊗≫
      D.T ◁ Y'.below ⊗≫ 𝟙 (D.T ⊗ (Y'.X ⊗ D.T)) =
        𝟙 (Y'.X ⊗ (D.T ⊗ D.T)) ⊗≫ Y'.X ◁ vertexAt D i ⊗≫ Y'.sigma i.rev ▷ D.T ⊗≫
          𝟙 (D.T ⊗ (Y'.X ⊗ D.T)) := by
    have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) (Y'.isCrossing_sigma i.rev).right.symm (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
    have hv : vertexAt D i ≫ contraction (D.actAt i.rev) D.bimodule.actLeft = vertexAt D i := by
      simpa only [Fin.rev_rev] using vertexAt_contraction D i.rev
    calc
      _ = 𝟙 _ ⊗≫ Y'.X ◁ vertexAt D i ⊗≫ (Y'.sigma i.rev ▷ D.T ≫ (α_ D.T Y'.X D.T).hom ≫
          D.T ◁ Y'.below ≫ (α_ D.T Y'.X D.T).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y'.X ◁ (vertexAt D i ≫ contraction (D.actAt i.rev) D.bimodule.actLeft) ⊗≫
          Y'.sigma i.rev ▷ D.T ⊗≫ 𝟙 _ := by
        rw [e]; monoidal
      _ = _ := by rw [hv]
  have h₃ : 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ (Y'.Xᘁ : C))) ⊗≫ D.T ◁ dualPass Y' i ⊗≫
      dualSigmaBar Y' i ▷ (D.Tᘁ : C) ⊗≫ (Y'.Xᘁ : C) ◁ lineCapRight D ⊗≫ 𝟙 (Y'.Xᘁ : C) =
        𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ (Y'.Xᘁ : C))) ⊗≫ D.T ◁ contraction
          (dualActLeft D.bimodule.actLeft) (dualActRight θ Y'.bimodule.actRight) ⊗≫
            lineCapRight D ▷ (Y'.Xᘁ : C) ⊗≫ 𝟙 (Y'.Xᘁ : C) := by
    have e : 𝟙 (D.T ⊗ ((Y'.Xᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫ dualSigmaBar Y' i ▷ (D.Tᘁ : C) ⊗≫
        (Y'.Xᘁ : C) ◁ lineCapRight D ⊗≫ 𝟙 (Y'.Xᘁ : C) =
          𝟙 (D.T ⊗ ((Y'.Xᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫ D.T ◁ dualPassBar Y' i ⊗≫
            lineCapRight D ▷ (Y'.Xᘁ : C) ⊗≫ 𝟙 (Y'.Xᘁ : C) :=
      sigmaBar_lineCapRight Y'.dualObject i
    have e' : dualPass Y' i ≫ dualPassBar Y' i =
        contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ Y'.bimodule.actRight) :=
      passDual_passDualBar Y'.dualObject i
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ dualPass Y' i ⊗≫ (𝟙 (D.T ⊗ ((Y'.Xᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
          dualSigmaBar Y' i ▷ (D.Tᘁ : C) ⊗≫ (Y'.Xᘁ : C) ◁ lineCapRight D ⊗≫
            𝟙 (Y'.Xᘁ : C)) := by monoidal
      _ = _ := by rw [e, ← e']; monoidal
  have h₄ : 𝟙 (Y'.X ⊗ (D.T ⊗ (Y'.Xᘁ : C))) ⊗≫ Y'.sigma i.rev ▷ (Y'.Xᘁ : C) ⊗≫
      D.T ◁ strandCapRight Y' ⊗≫ 𝟙 D.T =
        𝟙 (Y'.X ⊗ (D.T ⊗ (Y'.Xᘁ : C))) ⊗≫ Y'.X ◁ dualSigmaBar Y' i.rev ⊗≫
          strandCapRight Y' ▷ D.T ⊗≫ 𝟙 D.T :=
    Eq.trans (by monoidal) ((congrArg (fun z => (α_ Y'.X D.T (Y'.Xᘁ : C)).inv ≫ z ≫ (ρ_ D.T).hom)
      (strandCapRight_sigma Y' i.rev)).trans (by monoidal))
  have h₅ : 𝟙 (D.T ⊗ (D.T ⊗ (Y'.Xᘁ : C))) ⊗≫ vertexAt D i ▷ (Y'.Xᘁ : C) ⊗≫
      D.T ◁ dualSigmaBar Y' i ⊗≫ dualSigmaBar Y' i.rev ▷ D.T ⊗≫ 𝟙 ((Y'.Xᘁ : C) ⊗ (D.T ⊗ D.T)) =
        𝟙 (D.T ⊗ (D.T ⊗ (Y'.Xᘁ : C))) ⊗≫ D.T ◁ dualSigmaBar Y' i.rev ⊗≫
          dualSigmaBar Y' i ▷ D.T ⊗≫ (Y'.Xᘁ : C) ◁ vertexAt D i ⊗≫
            𝟙 ((Y'.Xᘁ : C) ⊗ (D.T ⊗ D.T)) := by
    have e : vertexAt D i ▷ (Y'.Xᘁ : C) ≫ crossPair (dualSigmaBar Y' i.rev) (dualSigmaBar Y' i) =
        crossPair (dualSigmaBar Y' i) (dualSigmaBar Y' i.rev) ≫ (Y'.Xᘁ : C) ◁ vertexAt D i :=
      sigmaBar_vertexAt Y'.dualObject i
    exact Eq.trans (by simp only [crossPair]; monoidal)
      ((congrArg (fun z => (α_ D.T D.T (Y'.Xᘁ : C)).inv ≫ z) e).trans
        (by simp only [crossPair]; monoidal))
  have h₈ : 𝟙 (Y.X ⊗ ((Y'.Xᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫ Y.X ◁ dualPassBar Y' i ⊗≫
      passDualBar Y i ▷ (Y'.Xᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ bendBottom (strandCapRight Y') (strandCupRight X) (strandCoupon f) ⊗≫
          𝟙 ((D.Tᘁ : C) ⊗ ((X.Xᘁ : C) ⊗ X'.X)) =
      𝟙 (Y.X ⊗ ((Y'.Xᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
        bendBottom (strandCapRight Y') (strandCupRight X) (strandCoupon f) ▷ (D.Tᘁ : C) ⊗≫
          (X.Xᘁ : C) ◁ passDualBar X' i ⊗≫ dualPassBar X i ▷ X'.X ⊗≫
            𝟙 ((D.Tᘁ : C) ⊗ ((X.Xᘁ : C) ⊗ X'.X)) := by
    have e : bendBottom (strandCapRight Y') (strandCupRight X) (strandCoupon f) ▷ (D.Tᘁ : C) ≫
        crossPair (dualPassBar X i) (passDualBar X' i) =
          crossPair (passDualBar Y i) (dualPassBar Y' i) ≫
            (D.Tᘁ : C) ◁ bendBottom (strandCapRight Y') (strandCupRight X) (strandCoupon f) := by
      rw [← strandCoupon_bendBottom hD f]
      exact strandCoupon_passDualBar (bendBottom (evaluationTwisted (orbifoldTwist D) Y')
        (TensorCat.coevaluationTwisted (orbifoldTwist D) X) f) i
    exact Eq.trans (by simp only [crossPair]; monoidal)
      ((congrArg (fun z => (α_ Y.X (Y'.Xᘁ : C) (D.Tᘁ : C)).inv ≫ z) e.symm).trans
        (by simp only [crossPair]; monoidal))
  exact bendBottom_dressed (contraction_nestedCap Y') h₂ h₃ h₄ h₅ (lineCupRight_sigmaBar Y i)
    (lineCupRight_sigmaBar Y'.dualObject i) h₈

end FurtherTheorems.GeneralisedOrbifolds

end
