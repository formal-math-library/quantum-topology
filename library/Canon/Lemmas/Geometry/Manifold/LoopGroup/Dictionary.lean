/-
A compact Lie group as a group of unitary matrices, with its Lie algebra.
-/
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationImmersion
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The dictionary with unitary matrices

A compact Lie group `G` has a faithful unitary representation, which is a smooth immersion and
whose differential at one is an isomorphism of the model space with the Lie algebra of the image,
taking the adjoint action to conjugation.

## Main results

* `LieGroup.exists_equiv_lieAlgebra`: the isomorphism.
* `LieGroup.exists_unitary_lieAlgebra`: the representation with all its data.
-/

open Function Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

open ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G]

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}

/-- The differential at one as an isomorphism onto the Lie algebra of the image. -/
theorem exists_equiv_lieAlgebra (hφ : Continuous φ) (hinj : Injective φ) :
    ∃ (𝔤 : Submodule ℝ A) (e : E ≃L[ℝ] 𝔤),
      (∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange φ)) ∧
      (∀ v, (e v : A) = repDeriv φ v) ∧
      ∀ g v, (e (chartAd 𝓘(ℝ, E) g v) : A) = φ g * e v * φ g⁻¹ := by
  let L : E →ₗ[ℝ] A := (repDeriv (E := E) φ).toLinearMap
  let e : E ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L (repDeriv_injective hφ hinj)).toContinuousLinearEquiv
  have he : ∀ v, (e v : A) = repDeriv φ v := fun v => rfl
  refine ⟨LinearMap.range L, e, fun X => ?_, he, fun g v => ?_⟩
  · rw [← range_repDeriv (E := E) hφ hinj]
    rfl
  · rw [he, he, repDeriv_chartAd hφ g v]

end Algebra

/-- **The representation.** -/
theorem exists_unitary_lieAlgebra :
    ∃ (n : ℕ) (ι : G →* Matrix (Fin n) (Fin n) ℂ) (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
      (e : E ≃L[ℝ] 𝔤), Continuous ι ∧ Injective ι ∧ (∀ g, ι g ∈ unitary _) ∧
      (∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ ι ∧
      (∀ g, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ι g)) ∧
      (∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv ι v) ∧
      ∀ g v, (e (chartAd 𝓘(ℝ, E) g v) : Matrix (Fin n) (Fin n) ℂ) = ι g * e v * star (ι g) := by
  obtain ⟨n, ι, hι, hinj, hu⟩ := exists_injective_unitary_representation E G
  obtain ⟨𝔤, e, h𝔤, he, hAd⟩ := exists_equiv_lieAlgebra (E := E) hι hinj
  refine ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, contMDiff_rep hι, injective_mfderiv_rep hι hinj, he,
    fun g v => ?_⟩
  rw [hAd, show star (ι g) = ι g⁻¹ from left_inv_eq_right_inv (Unitary.mem_iff.1 (hu g)).1
    (by rw [← map_mul, mul_inv_cancel, map_one])]

end LieGroup
