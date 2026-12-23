/-
Compact simply connected Lie groups as groups of unitary matrices.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Model

/-!
# Compact simply connected Lie groups as groups of unitary matrices

## Main results

* `FurtherProofs.CompactFactors.exists_matrixForm`
-/

open LieAlgebra.IsKilling LieGroup
open scoped ContDiff Manifold Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherProofs.CompactFactors

/-- A compact simply connected Lie group is a simply connected compact group of unitary matrices,
and the differential extends to its complexified Lie algebra. -/
theorem exists_matrixForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type*) [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] :
    ∃ (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
      (φ : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      Continuous ρ ∧ Function.Injective ρ ∧
      IsSimplyConnectedCompactForm
        (ρ.range.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ ∧
      ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, φ (1 ⊗ₜ X) =
        repDeriv (E := E) ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ) X := by
  obtain ⟨n, K, -, e, ι, φ, hι, hφ, hd⟩ := VerlindeVolume.exists_complexifiedModel E G
  let ρ : G →* Matrix.unitaryGroup (Fin n) ℂ := K.subtype.comp e.toMulEquiv.toMonoidHom
  have hρ : ρ.range = K := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map,
      K.range_subtype]
  obtain rfl : ι = (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ := MonoidHom.ext hι
  exact ⟨n, ρ, φ, continuous_subtype_val.comp e.continuous,
    Subtype.val_injective.comp e.injective, hρ ▸ hφ, hd⟩

end FurtherProofs.CompactFactors
