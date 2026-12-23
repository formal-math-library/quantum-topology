/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceComponents.ComponentTube
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SurfaceValues
import Canon.Lemmas.FurtherProofs.PushForward.Orientations

/-!
# Tubes of connected surfaces for all levels

## Main results

* `FurtherNotions.SurfaceComponents.exists_levelTubes`: **tubes of connected surfaces** for which the
  images of classes are known from the values at the weights of the level.
-/

noncomputable section

open Module KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieAlgebra.IsKilling
  QuantumGroup FurtherProofs.PushForward FurtherProofs.PushPull Topology
open scoped Matrix.Norms.L2Operator TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction

/-- **Tubes of connected surfaces** for all levels: images of classes are known from the values at
the weights of the level. -/
theorem exists_levelTubes {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ D : ComponentTubes G (finrank ℂ L),
      (∀ g a b y k, (((D g a b).map.1 (y, 0)).1 k).1 =
        (SurfaceConnection.outMap G g a b).1 y.1 k) ∧
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
      (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e →
      (∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (matrixSubmonoid G)) →
    ∀ (h : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] (P : Type) [TopologicalSpace P] [MulAction G P]
      (τ : CompactOperatorBundle G (Conjugation G) K P), ¬ FiniteDimensional ℂ K →
      HasLevel φ H (fun _ => C) e τ (fun _ => (h : ℤ) + C.dualCoxeterNumber) →
    ∀ T : PowerSystem τ (finrank ℂ L), HasTubeValues C h D T := by
  have h := exists_orientations G L φ hG
  obtain ⟨O, hO⟩ := h
  have h := fun g p m => exists_componentTube hG (O g p m)
  choose D hD hI using h
  refine ⟨D, hD, fun H _ _ b N C e hC hcor h K _ _ _ _ P _ _ τ hK hτ T => ?_⟩
  have h := hO H b N C e hC hcor h K P τ hτ T
  obtain ⟨Φ, Ψ, hΨ, hT⟩ := h
  refine ⟨Φ, Ψ, fun k x => (hΨ k x _).2 rfl, fun g p m v => ?_, fun g p m v w hw => ?_⟩ <;>
    have h := hI g p m T hK (Ψ p v) <;> obtain ⟨y, hy, hDy⟩ := h
  · obtain ⟨w, rfl⟩ := (Ψ (m + 1)).surjective y
    exact ⟨w, hDy⟩
  · obtain rfl := hT g p m v w y hw hy
    exact hDy

end FurtherNotions.SurfaceComponents
