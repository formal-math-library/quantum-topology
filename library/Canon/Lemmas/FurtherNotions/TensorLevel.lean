/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.FurtherNotions.TensorMonodromy

/-!
# The level of a tensor product of twistings

The levels of twistings of a group acting on itself by conjugation add under tensor products.

## Main results

* `FurtherNotions.TensorMonodromy.hasLevel_tensor`: **levels add.**
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace FurtherNotions.TensorMonodromy

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- **Levels add** under tensor products of twistings of a group acting on itself by conjugation. -/
theorem hasLevel_tensor {n L J K₁ K₂ K P₁ P₂ P : Type} [Fintype n] [DecidableEq n] [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    {b : (rootSystem H).Base} {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G (Conjugation G) K₁ P₁}
    {τ₂ : CompactOperatorBundle G (Conjugation G) K₂ P₂}
    {τ : CompactOperatorBundle G (Conjugation G × Conjugation G) K P}
    (ν : Pairing τ₁ τ₂ τ ⟨.id _, fun _ _ => rfl⟩) {k₁ k₂ : J → ℤ}
    (h₁ : HasLevel φ H C e τ₁ k₁) (h₂ : HasLevel φ H C e τ₂ k₂) :
    HasLevel φ H C e (τ.pullback (⟨(ContinuousMap.id _).prodMk (.id _), fun _ _ => rfl⟩ :
      EquivariantMap G (Conjugation G) (Conjugation G × Conjugation G))) (k₁ + k₂) := by
  have hG := h₁.isCompactForm
  have hC := h₁.isFactorDecomposition
  obtain ⟨a, ha, hadd, -, hm₁⟩ := h₁.exists_monodromy
  obtain ⟨a', ha', -, -, hm₂⟩ := h₂.exists_monodromy
  obtain rfl : a = a' := funext fun y =>
    Subtype.ext (Subtype.ext ((ha y).trans (ha' y).symm))
  have hcont : Continuous a := by
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
    have h : Continuous fun y => toMatrix G (a y) :=
      (NormedSpace.exp_continuous.comp (by fun_prop)).congr fun y => (ha y).symm
    exact (h.subtype_mk _).subtype_mk _
  refine hasLevel_of_monodromies hG hC ha fun j i => ?_
  obtain ⟨ℓ₁, h₁, h₁', hm₁⟩ := hm₁ j i
  obtain ⟨ℓ₂, h₂, h₂', hm₂⟩ := hm₂ j i
  refine ⟨ℓ₁ + ℓ₂, fun i' => ?_, fun j' hj i' => ?_,
    hasLoopMonodromy_tensor ν ?_ (fun y s => ?_) hm₁ hm₂⟩
  · rw [Pi.add_apply, h₁, h₂, Pi.add_apply, Int.cast_add]
    ring
  · rw [Pi.add_apply, h₁' j' hj, h₂' j' hj, add_zero]
  · classical
    exact hcont.comp (continuous_pi fun x => by
      simp only [Pi.single_apply]
      split_ifs <;> fun_prop)
  · change a y * a _ * (a y)⁻¹ = a _
    rw [← hadd, add_comm, hadd, mul_inv_cancel_right]

end FurtherNotions.TensorMonodromy
