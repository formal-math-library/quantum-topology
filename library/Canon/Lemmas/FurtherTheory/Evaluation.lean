/-
The evaluation of the dual of a representation by weights.
-/
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRepDual
import Mathlib.LinearAlgebra.Contraction

/-!
# The evaluation of the dual

The pairing of the dual of a representation by weights with the representation, as a morphism to
the trivial representation.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The pairing of linear forms and vectors. -/
def evaluation (W : HadicWeightRep Λ B α) : dual W ⊗ W ⟶ 𝟙_ (HadicWeightRep Λ B α) where
  hom := contractLeft ℂ⟦X⟧ W.M
  comm_H x := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) w => neg_add_cancel (φ (W.H x w))
  comm_E i := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) w => by
    change -φ (W.E i (W.K (-α i) (W.K (α i) w))) + φ (W.E i w) = 0
    rw [← Module.End.mul_apply (W.K (-α i)), ← K_add, neg_add_cancel, K_zero,
      Module.End.one_apply, neg_add_cancel]
  comm_F i := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) w => by
    change -φ (W.K (α i) (W.F i w)) + φ (W.K (- -α i) (W.F i w)) = 0
    rw [neg_neg, neg_add_cancel]

end FurtherTheory
