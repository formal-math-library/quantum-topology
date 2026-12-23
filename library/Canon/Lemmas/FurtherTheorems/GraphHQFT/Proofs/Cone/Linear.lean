/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Weight

/-!
# Sums over cones are linear

## Main results

* `FurtherTheorems.GraphHQFT.isLinearMap_coneSum`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

/-- **The sum over a cone is linear** in the function of the new labels and states. -/
theorem isLinearMap_coneSum (l : Fin 3) (after : Bool) (sign : ι → Bool) (fst : ι → α) (snd : ι → β)
    (g : G) (y : ι → R.Label) (x₀ : α → R.Label) (x₁ : β → R.Label) (s : ι → ℕ) :
    IsLinearMap k (coneSum R l after sign fst snd g y x₀ x₁ s) where
  map_add F F' := by
    simp only [coneSum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul c F := by
    simp only [coneSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl
      fun ν _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun r _ => ?_
    ring

end FurtherTheorems.GraphHQFT

end
