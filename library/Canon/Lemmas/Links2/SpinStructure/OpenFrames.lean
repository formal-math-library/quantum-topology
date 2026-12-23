/-
Frames over the image of an embedding of manifolds.
-/
import Canon.Lemmas.Links2.OrientedFrames.Restrict
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Published2.OrientedFrames.Differential

/-!
# Frames over the image of an embedding

A continuous family of frames of a manifold over points of an embedded manifold of the same
dimension, such as an open subset, is a continuous family of frames of the embedded manifold.

## Main results

* `Published2.OrientedFrames.exists_lift_differential`: the family of frames.
* `Published2.OrientedFrames.exists_lift_restrict`: the case of an open subset.
-/

open scoped Manifold
open Manifold Module

namespace Published2.OrientedFrames

universe u v

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {e : M → M'}
  {X : Type*} [TopologicalSpace X]

/-- A continuous family of frames over points in the image of an embedding `e` that preserves the
orientation comes from a continuous family of frames. -/
theorem exists_lift_differential (he : o.Preserves o' e) (hc : ContMDiff I I' 1 e)
    (hemb : Topology.IsEmbedding e) (γ : C(X, OrientedFrameBundle o'))
    (hγ : ∀ x, projection o' (γ x) ∈ Set.range e) :
    ∃ γ' : C(X, OrientedFrameBundle o), (differential he hc rfl).comp γ' = γ := by
  choose f hf using fun x => OrientedFrameBundle.mem_range_push he hc (γ x) (hγ x)
  exact ⟨⟨f, (OrientedFrameBundle.isEmbedding_push he hc hemb).continuous_iff.2
    (γ.continuous.congr fun x => (hf x).symm)⟩, ContinuousMap.ext hf⟩

end Embedding

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {X : Type*} [TopologicalSpace X]

/-- A continuous family of frames over points of an open subset `U` comes from a continuous family
of frames of `U`. -/
theorem exists_lift_restrict (U : TopologicalSpace.Opens M) (γ : C(X, OrientedFrameBundle o))
    (hγ : ∀ x, projection o (γ x) ∈ U) :
    ∃ γ' : C(X, OrientedFrameBundle (ManifoldOrientation.restrict o U)),
      (differential (ManifoldOrientation.preserves_restrict o U) contMDiff_subtype_val rfl).comp
        γ' = γ :=
  exists_lift_differential _ _ Topology.IsEmbedding.subtypeVal γ fun x => ⟨⟨_, hγ x⟩, rfl⟩

end Published2.OrientedFrames
