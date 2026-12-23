/-
The dimension of the complexification of a compact group.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.LowDimensionalTopology.Complexification.Differential
import Canon.Lemmas.FurtherProofs.CompactFactors.Products

/-!
# The dimension of a complexification

## Main results

* `HopfAlgebra.IsComplexification.finrank_pointDerivation`: the complexification of a simply
  connected compact Lie group has the dimension of the group.
-/

open HopfAlgebra Module TensorProduct
open LowDimensionalTopology.Complexification
open FurtherProofs.CompactFactors (exists_bialgHom)
open scoped Manifold ContDiff

noncomputable section

namespace HopfAlgebra.IsComplexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}

variable (E) in
/-- **The complexification has the dimension of the group.** -/
theorem finrank_pointDerivation (hι : IsComplexification ι) :
    finrank ℂ (PointDerivation ℂ A) = finrank ℝ E := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ, hρ, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  have hκ : IsComplexification (toPoints ρ) := isComplexification_toPoints hρ hinj hu
  obtain ⟨f, hf⟩ := exists_bialgHom hι hκ (q := .id G) continuous_id
  obtain ⟨f', hf'⟩ := exists_bialgHom hκ hι (q := .id G) continuous_id
  have h1 (a : A) : f (f' a) = a := hι.injective (funext fun g => (hf g _).trans (hf' g a))
  have h2 (a : ClosureRing ρ) : f' (f a) = a :=
    hκ.injective (funext fun g => (hf' g _).trans (hf g a))
  have h3 : Function.Bijective (PointDerivation.map f) := Function.bijective_iff_has_inverse.2
    ⟨PointDerivation.map f', fun ξ => PointDerivation.ext fun a =>
      congrArg (PointDerivation.toForm ℂ A ξ) (h1 a), fun ξ => PointDerivation.ext fun a =>
      congrArg (PointDerivation.toForm ℂ _ ξ) (h2 a)⟩
  have h4 : Function.Surjective ((differential E hρ hu).liftBaseChange ℂ) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_differential (E := E) hρ hu hinj,
      Submodule.span_le]
    rintro _ ⟨Z, rfl⟩
    exact ⟨1 ⊗ₜ Z, by simp⟩
  rw [(LinearEquiv.ofBijective (PointDerivation.map f).toLinearMap h3).finrank_eq,
    ← (LinearEquiv.ofBijective _ ⟨liftBaseChange_differential_injective hρ hu hinj, h4⟩).finrank_eq,
    finrank_baseChange]
  rfl

end HopfAlgebra.IsComplexification
