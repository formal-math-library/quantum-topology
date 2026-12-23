/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Invariant open subsets of Hamiltonian loop group spaces

## Main results

* `LieGroup.IsHamiltonianLoopSpace.restrict`: an invariant open subset is again a Hamiltonian loop
  group space.
-/

open Set Filter Function TopologicalSpace SobolevCircle
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type v}
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [MulAction (SobolevLoop E G s) N] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}

/-- The restriction of a Hamiltonian loop group space to an invariant open subset. -/
theorem IsHamiltonianLoopSpace.restrict (h : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ Ψ) (V : Opens N)
    [MulAction (SobolevLoop E G s) V]
    (hval : ∀ (γ : SobolevLoop E G s) (x : V), ((γ • x : V) : N) = γ • (x : N)) :
    IsHamiltonianLoopSpace 𝓘(ℝ, F) m
      (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) σ) (fun x : V => Ψ x) := by
  have := h.contMDiffSMul
  have hv : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (Subtype.val : V → N) := contMDiff_subtype_val
  have hvd : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) :=
    hv.mdifferentiable (by simp)
  have hsm : ContMDiffSMul 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ∞ (SobolevLoop E G s) V := by
    refine ⟨fun p => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_⟩
    have h1 : ContMDiffAt (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F))
        (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F)) ∞
        (fun y : SobolevLoop E G s × V => (y.1, (y.2 : N))) p :=
      contMDiffAt_fst.prodMk ((hv p.2).comp p contMDiffAt_snd)
    refine (ContMDiffAt.comp p (ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, LoopAlgebra E s))
      (I' := 𝓘(ℝ, F)) (n := ∞) (p.1, (p.2 : N))) h1).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hval y.1 y.2
  have hpair : ∀ (x : V) (u w : TangentSpace 𝓘(ℝ, F) x),
      Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) σ x ![u, w] =
        σ (x : N) ![u, w] := fun x u w => by
    rw [Manifold.pullback_apply]
    exact congrArg (σ (x : N)) (funext fun i => by
      rw [Manifold.mfderiv_opens_subtype_val]
      fin_cases i <;> rfl)
  have hΨv : ∀ x : V, ∀ w : TangentSpace 𝓘(ℝ, F) x,
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun y : V => Ψ y) x w =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ (x : N) w := fun x w => by
    refine (mfderiv_comp_apply x ((h.contMDiff_momentMap.mdifferentiable (by simp)) _)
      (hvd x) w).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val]
    rfl
  exact
  { completeSpace := h.completeSpace
    boundarylessManifold := inferInstance
    contMDiffSMul := hsm
    isSmoothForm := h.isSmoothForm.pullback hv
    contMDiff_momentMap := h.contMDiff_momentMap.comp hv
    momentMap_smul := fun γ x => by
      show Ψ ((γ • x : V) : N) = _
      rw [hval, h.momentMap_smul]
    pullback_smul := fun γ => by
      have hγ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) fun x : N => γ • x := fun x =>
        mdifferentiableAt_const_smul 𝓘(ℝ, LoopAlgebra E s) γ x
      have hγV : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) fun x : V => γ • x := fun x =>
        mdifferentiableAt_const_smul 𝓘(ℝ, LoopAlgebra E s) γ x
      rw [← Manifold.pullback_comp_form hvd hγV,
        show (Subtype.val : V → N) ∘ (fun x : V => γ • x) = (fun x : N => γ • x) ∘ Subtype.val from
          funext fun x => hval γ x, Manifold.pullback_comp_form hγ hvd, h.pullback_smul]
    extDeriv_eq_zero := by
      rw [Manifold.extDeriv_pullback h.isSmoothForm hv, h.extDeriv_eq_zero]
      exact Manifold.pullback_zero _
    apply_generatingVectorField := fun ξ x v => by
      have hgen : (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ x : F) =
          generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ (x : N) := by
        have h1 := mfderiv_comp_apply_of_eq (g := (Subtype.val : V → N))
          (f := fun γ : SobolevLoop E G s => γ • x) 1 (hvd x)
          (mdifferentiableAt_orbitMap x 1) (one_smul _ x) ξ
        rw [show (Subtype.val : V → N) ∘ (fun γ : SobolevLoop E G s => γ • x) =
            fun γ => γ • (x : N) from funext fun γ => hval γ x,
          Manifold.mfderiv_opens_subtype_val] at h1
        exact h1.symm
      rw [hpair, hgen, hΨv]
      exact h.apply_generatingVectorField ξ (x : N) v
    eq_zero_of_forall := fun x u hu =>
      h.eq_zero_of_forall (x : N) u fun w => (hpair x u w).symm.trans (hu w) }

end LieGroup
