/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.FurtherProofs.PushForward.LevelPoint

/-!
# Existence of the points where the Verlinde ring is evaluated

## Main results

* `FurtherProofs.PushForward.exists_levelPoint`
-/

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup
open scoped Matrix Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*}
  [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- For each tuple of weights the torus has a point where its characters are the exponentials of
the Verlinde ring. -/
theorem exists_levelPoint
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (matrixSubmonoid G))
    (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support) (k : J → ℕ) (σ : ∀ j, I j → ℤ) :
    ∃ t : G, IsLevelPoint φ H C e k σ t := by
  let v (j : J) : I j → ℤ := (Matrix.diagonal (fun i => ((C j).d i : ℤ)) * (C j).cartan.adjugate) *ᵥ
    (σ j + (C j).rho)
  let N (j : J) : ℝ := (C j).index * (C j).rootNorm (C j).highestRoot *
    (k j + (C j).dualCoxeterNumber)
  let y (x : Σ j, I j) : ℝ := 2 * v x.1 x.2 / N x.1
  let X : lieSubmodule G := ⟨∑ x, y x • ((2 * Real.pi * Complex.I : ℂ) •
    φ ((rootSystem H).coroot (e x : H.root) : H)), Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (mem_lieSubmodule.2 (hint _ (e x).2))⟩
  refine ⟨expGroup X, y, toMatrix_expGroup X, fun μ => ?_⟩
  have h (j : J) : Verlinde.torusCharacter (C j) (k j) (μ j) (σ j) =
      Complex.exp (∑ i, 2 * Real.pi * Complex.I * (y ⟨j, i⟩ * μ j i)) := by
    have hs : (C j).scaledWeightForm (μ j) (σ j + (C j).rho) = ∑ i, μ j i * v j i := rfl
    rw [Verlinde.torusCharacter, hs]
    simp only [y, N]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ => by ring)
  simp only [h, ← Complex.exp_sum, weightExp, Circle.coe_exp, LieStrata.weightForm_apply,
    Fintype.sum_sigma]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring)

end FurtherProofs.PushForward
