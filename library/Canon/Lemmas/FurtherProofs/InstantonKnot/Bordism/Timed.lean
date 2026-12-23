/-
Four-manifolds which are cylinders over a closed three-manifold far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Manifold3.MappingTorus

/-!
# Four-manifolds with a proper time

## Main definitions

* `FurtherProofs.InstantonKnot.IsDivision o a`: closed three-manifolds which consist of slices.
* `FurtherProofs.InstantonKnot.IsTimed o oM i t b`: four-manifolds with a proper time, which are
  cylinders far out.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y M : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]

/-- The closed oriented three-manifold `Y` consists of the slices `N`, by the maps `a`. -/
structure IsDivision {ι : Type} {N : ι → FloerSlice} (o : Manifold.Orientation (𝓡 3) Y)
    (a : ∀ i, (N i).Space → Y) : Prop where
  isLocalDiffeomorph (i : ι) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a i)
  preserves (i : ι) : (N i).marked.orientation.Preserves o (a i)
  bijective : Bijective fun p : Σ i, (N i).Space => a p.1 p.2

/-- Outside the times between `-b` and `b` the oriented four-manifold `M` with the proper time `t`
is the cylinder over `Y`, by the map `i`. -/
structure IsTimed (o : Manifold.Orientation (𝓡 3) Y)
    (oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (i : OpenPartialHomeomorph (ℝ × Y) M)
    (t : M → ℝ) (b : ℝ) : Prop where
  mem_source (p : ℝ × Y) : b < |p.1| → p ∈ i.source
  mem_target (z : M) : b < |t z| → z ∈ i.target
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i i.source
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i.symm i.target
  preservesAt : ∀ q ∈ i.source, (realLine.prod o).PreservesAt oM i q
  continuous_time : Continuous t
  time_apply : ∀ q ∈ i.source, t (i q) = q.1
  isCompact_time (a b : ℝ) : IsCompact (t ⁻¹' Icc a b)
  exists_mem_connectedComponent (z : M) (a : ℝ) : ∃ z' ∈ connectedComponent z, a < |t z'|

end FurtherProofs.InstantonKnot
