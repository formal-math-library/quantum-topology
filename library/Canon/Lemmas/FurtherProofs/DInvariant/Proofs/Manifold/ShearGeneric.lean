import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Generic shears of an immersed manifold

Let `f` be a smooth map from a manifold `M`, with or without boundary, to `E × ℝ`, with `E`
finite-dimensional; the second coordinate of `E × ℝ` is the height.  The linear shear
`(x, s) ↦ (x, s + ℓ x)` by a linear functional `ℓ` on `E` replaces the height `y ↦ (f y).2` on `M`
by `y ↦ (f y).2 + ℓ (f y).1`.
-/

open Set Filter

open scoped ContDiff Topology Manifold

namespace FurtherProofs.DInvariant.Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Stability

variable [IsManifold I 1 M] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The differential of a continuously differentiable map from a manifold to a normed space is a
continuous map on the tangent bundle. -/
theorem continuous_mfderiv_apply_of_contMDiff {f : M → A} (hf : ContMDiff I 𝓘(ℝ, A) 1 f) :
    Continuous fun ξ : TangentBundle I M => (mfderiv I 𝓘(ℝ, A) f ξ.1 ξ.2 : A) := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, A) f) := hf.continuous_tangentMap le_rfl
  have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, A) A => (q.2 : A) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous
  exact h2.comp h1

end Stability

end FurtherProofs.DInvariant.Manifold
