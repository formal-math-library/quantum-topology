/-
Turns of the line of a special orbifold datum, and strands that pass the turned line.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.StrandTurns

/-!
# Turns of lines

The turns of the line `T` carry `ψ` on the sheets on its right and `ψ⁻¹` on its left, or the
inverses.  A strand of `C_A` passes the turned line by its crossing, bent.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.lineCup`, `lineCap`, `lineCupRight`, `lineCapRight`: the turns.
* `FurtherTheorems.GeneralisedOrbifolds.passDual`, `passDualBar`: a strand passes the turned line.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of a turn of the line. -/
def lineWeight : D.T ≅ D.T :=
  D.leftWeight.symm ≪≫ D.sheetWeight 0 ≪≫ D.sheetWeight 1

/-- The cup of the line and its dual on the right. -/
def lineCup : 𝟙_ C ⟶ D.T ⊗ (D.Tᘁ : C) :=
  η_ D.T (D.Tᘁ : C) ≫ (lineWeight D).hom ▷ (D.Tᘁ : C)

/-- The cap of the line and its dual on the left. -/
def lineCap : (D.Tᘁ : C) ⊗ D.T ⟶ 𝟙_ C :=
  (D.Tᘁ : C) ◁ (lineWeight D).inv ≫ ε_ D.T (D.Tᘁ : C)

/-- The cup of the line and its dual on the left. -/
def lineCupRight : 𝟙_ C ⟶ (D.Tᘁ : C) ⊗ D.T :=
  TensorCat.coevaluationTwisted θ D.T ≫ (D.Tᘁ : C) ◁ (lineWeight D).inv

/-- The cap of the line and its dual on the right. -/
def lineCapRight : D.T ⊗ (D.Tᘁ : C) ⟶ 𝟙_ C :=
  (lineWeight D).hom ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T

variable {D} (X : D.CrossingObject) (i : Fin 2)

/-- A strand passes the turned line from the left region onto the sheet `i`. -/
def passDual : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C) :=
  (D.Tᘁ : C) ◁ (X.rightWeight.inv ≫ X.leftWeight.hom) ≫ D.bendCrossing (X.sigma i) ≫
    (X.leftWeight.inv ≫ X.rightWeight.hom) ▷ (D.Tᘁ : C)

/-- A strand passes the turned line back from the sheet `i`. -/
def passDualBar : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X :=
  (X.leftWeight.inv ≫ X.rightWeight.hom) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (X.sigmaBar i) ≫
    (D.Tᘁ : C) ◁ (X.rightWeight.inv ≫ X.leftWeight.hom)

end FurtherTheorems.GeneralisedOrbifolds

end
