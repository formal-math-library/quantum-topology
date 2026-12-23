/-
The morphisms of weight representations commute with the quantum group, and conversely.
-/
import Canon.Lemmas.FurtherTheory.HadicRep.QuantumAlgebra

/-!
# Morphisms of weight representations

The morphisms of weight representations of the h-adic quantum group are defined by the generators.
They are the linear maps that commute with all elements of the quantum group.

## Main results

* `FurtherTheory.exists_hom_eq_iff_forall_quantumAlgebra`
-/

noncomputable section

namespace FurtherTheory

open QuantumGroup PowerSeries
open scoped PowerSeries

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **Morphisms are the maps that commute with the quantum group.**  A linear map between weight
representations is a morphism, that is, it commutes with the generators `H x`, `E i` and `F i`,
exactly when it commutes with every element of the quantum group. -/
theorem exists_hom_eq_iff_forall_quantumAlgebra (M N : HadicWeightRep Λ B α)
    (f : M.M →ₗ[ℂ⟦X⟧] N.M) :
    (∃ g : HadicWeightRep.Hom M N, g.hom = f) ↔
      ∀ (u : quantumAlgebra Λ B α) (m : M.M), f (u.1 M m) = u.1 N (f m) := by
  constructor
  · rintro ⟨g, rfl⟩ u m
    exact quantumAlgebra_hom u (W := M) (W' := N) g m
  · intro h
    have key : ∀ g, f ∘ₗ generatorOp M g = generatorOp N g ∘ₗ f := fun g => by
      refine LinearMap.ext fun m => ?_
      have h' : f (generatorMatrix M g 0 1 m) = generatorMatrix N g 0 1 (f m) :=
        h (quantumEntry g 0 1) m
      rwa [generatorMatrix_zero_one, generatorMatrix_zero_one] at h'
    exact ⟨⟨f, fun x => key (.inl x), fun i => key (.inr (.inl i)), fun i => key (.inr (.inr i))⟩,
      rfl⟩

end FurtherTheory
