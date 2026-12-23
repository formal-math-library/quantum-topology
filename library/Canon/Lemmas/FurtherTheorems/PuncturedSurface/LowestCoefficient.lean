/-
The coefficients of lowest weight on a reductive group.
-/
import Canon.ChainFactorization.ClassicalFunctions

/-!
# Coefficients of lowest weight

* `FurtherTheorems.PuncturedSurface.IsLowestCoefficient`: the functions `g ↦ φ (g v)` on `G`, for a
  vector `v` of lowest weight and a linear form `φ` of the same weight with `φ v = 1`.
-/

open QuantumGroup QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The function `c` on `G` is `g ↦ φ (g v)`, for a vector `v` of lowest weight `x` of a
representation and a linear form `φ` that vanishes on the other weights, with `φ v = 1`. -/
def IsLowestCoefficient (x : Λ) (c : ClassicalFunctions G) : Prop :=
  ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) (v : V.V) (φ : Module.Dual ℂ V.V),
    v ∈ weightSpace G ℂ V.ρ x ∧ φ v = 1 ∧
      (∀ y ≠ x, ∀ u ∈ weightSpace G ℂ V.ρ y, φ u = 0) ∧
      (∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 →
        weightSpace G ℂ V.ρ (x - Finsupp.linearCombination ℤ G.root ν) = ⊥) ∧
      c = ClassicalFunctions.coeff V v φ

end FurtherTheorems.PuncturedSurface

end
