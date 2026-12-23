/-
A module 2-category over its endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationPrisms

/-!
# The evaluation module

* `FurtherProofs.EmergentFermions.evalModule`: a module 2-category is one over the monoidal
  2-category of its linear endofunctors, which act by evaluation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The endofunctors of a module 2-category act on it by evaluation. -/
def evalModule : ModuleTwoCategory (OppEnd.monoidal k A) M where
  toActionData := evalData k A
  pentagonator := evalPentagon k A
  pentagonator_naturality := evalPentagon_naturality k A
  lambda := evalLambda k A
  lambda_naturality := evalLambda_naturality k A
  mu := evalMu k A
  mu_naturality := evalMu_naturality k A
  associahedron := evalData_associahedron k A
  unitPrism₂ := evalData_unitPrism₂ k A
  unitPrism₃ := evalData_unitPrism₃ k A

end FurtherProofs.EmergentFermions

end
