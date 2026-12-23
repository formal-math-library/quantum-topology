import Canon.Geometry.Manifold.RegularValueOn
import Canon.Lemmas.FurtherNotions.MathlibLinks.Submersion

/-!
# Regular values of a smooth map in the terms of Mathlib's submersions

A value is regular throughout a set exactly when the map is a submersion at the points of the set
with this value: `FurtherNotions.MathlibLinks.isRegularValueOn_iff_isSubmersionAt`.
-/

open Function
open scoped Manifold ContDiff

namespace FurtherNotions.MathlibLinks

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → N}

/-- Agreement with Mathlib. A value of a smooth map is regular throughout a set exactly when the
map is a submersion at all the points of the set with that value. -/
theorem isRegularValueOn_iff_isSubmersionAt (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (y : N)
    (X : Set M) :
    Manifold.IsRegularValueOn 𝓘(ℝ, E) 𝓘(ℝ, E') f y X ↔
      ∀ x ∈ X, f x = y → Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x := by
  refine forall₃_congr fun x _ _ => ⟨fun h => ?_, fun ⟨_, _, _, h⟩ =>
    ⟨hf.mdifferentiable (by simp) x, surjective_mfderiv (by simp) h⟩⟩
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
  have hA : Module.finrank ℝ E' ≤ Module.finrank ℝ E :=
    LinearMap.finrank_le_finrank_of_surjective (f := (A : E →ₗ[ℝ] E')) h.2
  exact (isSubmersionAtOfComplement_of_surjective_mfderiv (by simp)
    (Fin (Module.finrank ℝ E - Module.finrank ℝ E') → ℝ) (by simp; omega) hf h.2).isSubmersionAt

end FurtherNotions.MathlibLinks
