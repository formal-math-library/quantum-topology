/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle

/-!
# The basic line bundle of a curve

The complexification of a simply connected compact group is a group with a cell, so the stack of its
bundles on a curve has a basic line bundle.  The sections of its powers are the vacua of the levels,
whose number is the Verlinde number.

## Main results

* `FurtherProofs.VerlindeRow.exists_basicLineBundle`: **the line bundle.**
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup CategoryTheory AlgebraicGeometry ClassicalLanglands
open KTheory KTheory.ConjugationTwisting HopfAlgebra LieAlgebra CFT StackVerlinde.Bridge
open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherProofs.VerlindeRow

/-- **Every curve has a basic line bundle** whose powers have the Verlinde numbers of sections. -/
theorem exists_basicLineBundle {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
    (e : (Σ _ : Unit, Fin N) ≃ ↥b.support) (hC : IsFactorDecomposition H b (fun _ => C) e)
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
    (g : ℕ) (S : Type) [TopologicalSpace S] (hS : Surface.IsOfType S g 0 0)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    (hX : Nonempty (analyticPoints X ≃ₜ S)) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (ι : G →* WithConv (B →ₐ[ℂ] ℂ))
      (η' : L ≃ₗ⁅ℂ⁆ HopfAlgebra.PointDerivation ℂ B)
      (β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ B)),
      HopfAlgebra.IsComplexification ι ∧
      H.IsLongRootNormalized (β.compl₁₂ η'.toLinearMap η'.toLinearMap) ∧
      ∃ ℒ : StackModule (Bun.toBase (C := X)
          (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))),
        Bun.IsBasicLineBundle X β ℒ ∧ ∀ h : ℕ,
          Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
          (finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
            Verlinde.number C h g := by
  obtain ⟨B, i₁, i₂, i₃, ι, η, β, hι, hβ, -, ℒ, hℒ, -, -, h⟩ :=
    exists_ampleLineBundle G L φ hG H b N C e hC hint g S hS X hX
  exact ⟨B, i₁, i₂, i₃, ι, η, β, hι, hβ, ℒ, hℒ, h⟩

end FurtherProofs.VerlindeRow

end
