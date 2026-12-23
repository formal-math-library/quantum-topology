/-
A strand of `C_A` that passes the dual of the line.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.LineTurns
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.LineSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DoubleDual
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BendSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Intertwiner

/-!
# Strands past the dual line

The weights of the turns of a strand of `C_A` and of the line pass the crossings of the two.  The
crossings of a strand with the dual line undo each other.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandTurn`: the weight of a turn of a strand.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandTurn_sigma`, `strandTurn_sigmaBar`: weights of turns at
  a crossing.
* `FurtherTheorems.GeneralisedOrbifolds.passDual_passDualBar`: crossings with the dual line.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of a turn, the sheets in either order. -/
theorem lineWeight_hom (i : Fin 2) :
    (lineWeight D).hom =
      D.leftWeight.inv ≫ (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · exact congrArg (D.leftWeight.inv ≫ ·) (D.sheetWeight_comm 0 1)

variable {D} (X : D.CrossingObject) (i : Fin 2)

/-- The weight of a turn of a strand. -/
def strandTurn : X.X ≅ X.X := X.leftWeight.symm ≪≫ X.rightWeight

/-- The weights of the turns of a strand and a line pass their crossing. -/
theorem strandTurn_sigma :
    (strandTurn X).hom ▷ D.T ≫ X.X ◁ (lineWeight D).hom ≫ X.sigma i =
      X.sigma i ≫ (lineWeight D).hom ▷ X.X ≫ D.T ◁ (strandTurn X).hom := by
  have h := X.isCrossing_sigma i
  have ha : X.rightWeight.hom ▷ D.T ≫ X.X ◁ D.leftWeight.inv ≫ X.sigma i = X.sigma i := by
    rw [← whisker_exchange_assoc, X.rightWeight_comp (X.below_sigma i),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have hb : X.sigma i ≫ D.leftWeight.inv ▷ X.X = X.leftWeight.inv ▷ D.T ≫ X.sigma i := by
    have e := actLeftBy_naturality h.left.symm D.psi.inv
    rw [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at e
    exact e.symm
  have hc : X.X ◁ (D.sheetWeight i).hom ≫ X.sigma i = X.sigma i ≫ D.T ◁ X.rightWeight.hom :=
    crossing_actRightBy h _
  have hd : X.sigma i ≫ (D.sheetWeight i).hom ▷ X.X = X.sigma i ≫ D.T ◁ X.leftWeight.hom :=
    (crossing_actLeftBy h D.isCentralEnd_psi).symm
  have he : X.X ◁ (D.sheetWeight i.rev).hom ≫ X.sigma i =
      X.sigma i ≫ (D.sheetWeight i.rev).hom ▷ X.X := crossing_actRightBy_rev h _
  rw [lineWeight_hom D i, strandTurn]
  simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [he, reassoc_of% hc, reassoc_of% ha, reassoc_of% hb, reassoc_of% hd,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, whisker_exchange]

section Bend

variable {Z Z' : C} (w : D.T ⟶ D.T)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A map of the line below a crossing is its dual above the bent crossing. -/
theorem whiskerLeft_bendCrossing (t : Z ⊗ D.T ⟶ D.T ⊗ Z) :
    D.bendCrossing (Z ◁ w ≫ t) = D.bendCrossing t ≫ Z ◁ (wᘁ) := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ (η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ ((Z ⊗ D.T) ◁ (wᘁ) ≫ t ▷ (D.Tᘁ : C)) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫
        (((D.Tᘁ : C) ⊗ D.T) ◁ (Z ◁ (wᘁ)) ≫ ε_ D.T (D.Tᘁ : C) ▷ (Z ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A map of the line above a crossing is its dual below the bent crossing. -/
theorem bendCrossing_whiskerRight (t : Z ⊗ D.T ⟶ D.T ⊗ Z) :
    D.bendCrossing (t ≫ w ▷ Z) = (wᘁ) ▷ Z ≫ D.bendCrossing t := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫
        ((D.Tᘁ : C) ◁ w ≫ ε_ D.T (D.Tᘁ : C)) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        ((D.Tᘁ : C) ◁ (t ▷ (D.Tᘁ : C)) ≫ (wᘁ) ▷ ((D.T ⊗ Z) ⊗ (D.Tᘁ : C))) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← rightAdjointMate_comp_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (((D.Tᘁ : C) ⊗ Z) ◁ η_ D.T (D.Tᘁ : C) ≫ ((wᘁ) ▷ Z) ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A map of the line below a crossing back is its dual above the bent crossing back. -/
theorem whiskerRight_bendCrossingBar (t : D.T ⊗ Z ⟶ Z ⊗ D.T) :
    D.bendCrossingBar (w ▷ Z ≫ t) = D.bendCrossingBar t ≫ (wᘁ) ▷ Z := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫ (D.Tᘁ : C) ◁ w) ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫ ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫
        ((wᘁ) ▷ ((D.T ⊗ Z) ⊗ (D.Tᘁ : C)) ≫ (D.Tᘁ : C) ◁ (t ▷ (D.Tᘁ : C))) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [coevaluationTwisted_whiskerLeft]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫
          (((wᘁ) ▷ Z) ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
            ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A map of the line above a crossing back is its dual below the bent crossing back. -/
theorem bendCrossingBar_whiskerLeft (t : D.T ⊗ Z ⟶ Z ⊗ D.T) :
    D.bendCrossingBar (t ≫ Z ◁ w) = Z ◁ (wᘁ) ≫ D.bendCrossingBar t := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ (w ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ (t ▷ (D.Tᘁ : C) ≫ (Z ⊗ D.T) ◁ (wᘁ)) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whiskerRight_evaluationTwisted]; monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ≫
          ((D.Tᘁ : C) ⊗ D.T) ◁ (Z ◁ (wᘁ))) ⊗≫
        (D.Tᘁ : C) ◁ t ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ Z) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Bend

/-- The weight of a turn of a line is linear. -/
theorem isLineMap_lineWeight : D.IsLineMap (lineWeight D).hom :=
  (IsLineMap.inv D D.isLineMap_leftWeight).comp
    ((D.isLineMap_sheetWeight 0).comp (D.isLineMap_sheetWeight 1))

/-- The weight of a turn of a strand is linear on the left. -/
theorem strandTurn_left : D.A ◁ (strandTurn X).hom ≫ X.bimodule.actLeft =
    X.bimodule.actLeft ≫ (strandTurn X).hom := by
  have h1 : D.A ◁ X.leftWeight.inv ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ X.leftWeight.inv :=
    whiskerLeft_actLeftBy X.bimodule.mul_actLeft D.isCentralEnd_psi_inv.mul_left
      D.isCentralEnd_psi_inv.mul_right
  have h2 : D.A ◁ X.rightWeight.hom ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ X.rightWeight.hom :=
    actRightBy_actLeft X.bimodule.actLeft_actRight _
  simp only [strandTurn, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h2, reassoc_of% h1]

/-- The weight of a turn of a strand is linear on the right. -/
theorem strandTurn_right : (strandTurn X).hom ▷ D.A ≫ X.bimodule.actRight =
    X.bimodule.actRight ≫ (strandTurn X).hom := by
  have h1 : X.leftWeight.inv ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ X.leftWeight.inv :=
    actLeftBy_actRight X.bimodule.actLeft_actRight _
  have h2 : X.rightWeight.hom ▷ D.A ≫ X.bimodule.actRight =
      X.bimodule.actRight ≫ X.rightWeight.hom :=
    whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right
  simp only [strandTurn, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, h2,
    reassoc_of% h1]

/-- The weights of the turns of a strand and a line pass their crossing back. -/
theorem strandTurn_sigmaBar :
    X.sigmaBar i ≫ (strandTurn X).hom ▷ D.T ≫ X.X ◁ (lineWeight D).hom =
      (lineWeight D).hom ▷ X.X ≫ D.T ◁ (strandTurn X).hom ≫ X.sigmaBar i := by
  have b1 : (strandTurn X).hom ▷ D.T ≫ X.below = X.below ≫ (strandTurn X).hom ▷ D.T :=
    whiskerRight_comp_contraction D (strandTurn_right X)
  have b2 : X.X ◁ (lineWeight D).hom ≫ X.below = X.below ≫ X.X ◁ (lineWeight D).hom :=
    whiskerLeft_comp_contraction D isLineMap_lineWeight.left
  have a1 : D.T ◁ (strandTurn X).hom ≫ X.above i = X.above i ≫ D.T ◁ (strandTurn X).hom :=
    whiskerLeft_comp_contraction D (strandTurn_left X)
  have a2 : (lineWeight D).hom ▷ X.X ≫ X.above i = X.above i ≫ (lineWeight D).hom ▷ X.X :=
    whiskerRight_comp_contraction D (isLineMap_lineWeight.sheet i)
  calc
    _ = X.sigmaBar i ≫ (strandTurn X).hom ▷ D.T ≫ X.X ◁ (lineWeight D).hom ≫ X.sigma i ≫
        X.sigmaBar i := by
      rw [X.sigma_sigmaBar i, b2, reassoc_of% b1, reassoc_of% X.sigmaBar_below i]
    _ = X.above i ≫ (lineWeight D).hom ▷ X.X ≫ D.T ◁ (strandTurn X).hom ≫ X.sigmaBar i := by
      rw [reassoc_of% strandTurn_sigma X i, reassoc_of% X.sigmaBar_sigma i]
    _ = _ := by
      rw [← reassoc_of% a2, ← reassoc_of% a1, X.above_sigmaBar i]

/-- The crossing of a strand with the dual line has weights of a turn of the strand. -/
theorem passDual_eq : passDual X i = (D.Tᘁ : C) ◁ (strandTurn X).inv ≫ D.bendCrossing (X.sigma i) ≫
    (strandTurn X).hom ▷ (D.Tᘁ : C) := rfl

/-- The crossing back of a strand with the dual line has weights of a turn of the strand. -/
theorem passDualBar_eq : passDualBar X i = (strandTurn X).hom ▷ (D.Tᘁ : C) ≫
    D.bendCrossingBar (X.sigmaBar i) ≫ (D.Tᘁ : C) ◁ (strandTurn X).inv := rfl

/-- The weight of a turn of the line at the crossing with the line reversed. -/
theorem lineWeight_passDual :
    ((lineWeight D).homᘁ) ▷ X.X ≫ passDual X i =
      D.bendCrossing (X.sigma i) ≫ X.X ◁ ((lineWeight D).homᘁ) := by
  have h := congrArg D.bendCrossing (strandTurn_sigma X i)
  rw [bendCrossing_eq_transpose, transpose_whiskerRight, ← bendCrossing_eq_transpose,
    whiskerLeft_bendCrossing, ← Category.assoc (X.sigma i), bendCrossing_eq_transpose D (_ ≫ _),
    transpose_whiskerLeft, ← bendCrossing_eq_transpose, bendCrossing_whiskerRight,
    Category.assoc] at h
  rw [passDual_eq, ← whisker_exchange_assoc, ← h, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Maps of the strand around a crossing back are around the bent crossing back. -/
theorem bendCrossingBar_conj {Z : C} (g h : Z ⟶ Z) (f : D.T ⊗ Z ⟶ Z ⊗ D.T) :
    D.bendCrossingBar (D.T ◁ g ≫ f ≫ h ▷ D.T) =
      g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar f ≫ (D.Tᘁ : C) ◁ h := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ▷ (Z ⊗ (D.Tᘁ : C)) ≫
          ((D.Tᘁ : C) ⊗ D.T) ◁ (g ▷ (D.Tᘁ : C))) ⊗≫ (D.Tᘁ : C) ◁ f ▷ (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ (h ▷ (D.T ⊗ (D.Tᘁ : C)) ≫ Z ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; monoidal

/-- The weight of a turn of the line at the crossing back with the line reversed. -/
theorem passDualBar_lineWeight :
    passDualBar X i ≫ ((lineWeight D).homᘁ) ▷ X.X =
      X.X ◁ ((lineWeight D).homᘁ) ≫ D.bendCrossingBar (X.sigmaBar i) := by
  have h := congrArg D.bendCrossingBar (strandTurn_sigmaBar X i)
  have e1 := bendCrossingBar_conj (𝟙 _) (strandTurn X).hom (X.sigmaBar i)
  have e2 := bendCrossingBar_conj (strandTurn X).hom (𝟙 _) (X.sigmaBar i)
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at e1 e2
  rw [← Category.assoc (X.sigmaBar i), bendCrossingBar_whiskerLeft, e1,
    whiskerRight_bendCrossingBar, e2, Category.assoc] at h
  rw [passDualBar_eq, Category.assoc, Category.assoc, whisker_exchange, ← reassoc_of% h,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The square of the weight of a turn of a strand. -/
theorem strandTurn_sq :
    (strandTurn X).hom ≫ (strandTurn X).hom = reversedWeight D X.bimodule := by
  have e : X.rightWeight.hom ≫ X.leftWeight.inv = X.leftWeight.inv ≫ X.rightWeight.hom :=
    X.psi_comm_left _
  have h1 : X.leftWeight.inv ≫ X.leftWeight.inv =
      actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) :=
    actLeftBy_comp X.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right
  have h2 : X.rightWeight.hom ≫ X.rightWeight.hom =
      actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) :=
    actRightBy_comp X.bimodule.actRight_mul _ D.psi_mul_left
  simp only [strandTurn, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, h2, reassoc_of% h1, reversedWeight]

/-- The crossings with the line reversed undo each other. -/
theorem passDual_passDualBar :
    passDual X i ≫ passDualBar X i =
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft := by
  have h := X.isCrossing_sigma i
  have b : D.bendCrossing (X.sigma i) ≫ reversedWeight D X.bimodule ▷ (D.Tᘁ : C) ≫
      D.bendCrossingBar (X.sigmaBar i) =
        contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
          (D.Tᘁ : C) ◁ reversedWeight D X.bimodule :=
    bend_bendBar h (X.isCrossingBar_sigmaBar i) (X.sigma_sigmaBar i) (X.sigmaBar_sigma i)
      (sigma_vertexAt_same X i) (slideBar_of_slide h (sigma_vertexAt_same X i))
  have c : (D.Tᘁ : C) ◁ (strandTurn X).hom ≫
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft =
        contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
          (D.Tᘁ : C) ◁ (strandTurn X).hom :=
    whiskerLeft_comp_contraction D (strandTurn_left X)
  rw [← strandTurn_sq, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    ← reassoc_of% c] at b
  simp only [passDual_eq, passDualBar_eq, Category.assoc]
  rw [reassoc_of% b, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end FurtherTheorems.GeneralisedOrbifolds
