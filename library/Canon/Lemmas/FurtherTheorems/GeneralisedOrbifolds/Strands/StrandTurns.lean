/-
Turns of strands of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualObject

/-!
# Turns of strands

The turns of a strand of `C_A` carry `ψ` on the region inside and `ψ⁻¹` on the region outside.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandCup`, `strandCap`, `strandCupRight`, `strandCapRight`.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject)

/-- The cup of a strand and its dual on the right. -/
def strandCup : 𝟙_ C ⟶ X.X ⊗ (X.Xᘁ : C) :=
  η_ X.X (X.Xᘁ : C) ≫ (X.leftWeight.inv ≫ X.rightWeight.hom) ▷ (X.Xᘁ : C)

/-- The cap of a strand and its dual on the left. -/
def strandCap : (X.Xᘁ : C) ⊗ X.X ⟶ 𝟙_ C :=
  (X.Xᘁ : C) ◁ (X.rightWeight.inv ≫ X.leftWeight.hom) ≫ ε_ X.X (X.Xᘁ : C)

/-- The cup of a strand and its dual on the left. -/
def strandCupRight : 𝟙_ C ⟶ (X.Xᘁ : C) ⊗ X.X :=
  TensorCat.coevaluationTwisted θ X.X ≫ (X.Xᘁ : C) ◁ (X.rightWeight.inv ≫ X.leftWeight.hom)

/-- The cap of a strand and its dual on the right. -/
def strandCapRight : X.X ⊗ (X.Xᘁ : C) ⟶ 𝟙_ C :=
  (X.leftWeight.inv ≫ X.rightWeight.hom) ▷ (X.Xᘁ : C) ≫ evaluationTwisted θ X.X

end FurtherTheorems.GeneralisedOrbifolds

end
