import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.WideStrip
import Canon.Lemmas.Skein.SpaceLocalDiffeomorph

/-!
# Orientation-preserving parametrisations by `ℝ³`

## Main results

* `FurtherProofs.DInvariant.Skein.CoreTube.isOpen_range_of_preserves`: the range is open.
* `FurtherProofs.DInvariant.Skein.CoreTube.contMDiffOn_invFunOn_of_preserves`: the inverse is
  smooth on it. -/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein.CoreTube

open _root_.Skein.CoreTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}

/-- The range of a smooth orientation-preserving map of `ℝ³` is open. -/
theorem isOpen_range_of_preserves (hι : ContMDiff (𝓡 3) I ∞ ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) : IsOpen (range ι) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  have hloc := isLocalDiffeomorphAt_of_preserves hι ho x
  refine mem_of_superset (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
    fun y hy => ⟨hloc.localInverse y, hloc.localInverse_right_inv hy⟩

/-- The inverse of a smooth injective orientation-preserving map of `ℝ³` is smooth on its
range. -/
theorem contMDiffOn_invFunOn_of_preserves (hι : ContMDiff (𝓡 3) I ∞ ι)
    (hinj : Function.Injective ι) (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) :
    ContMDiffOn I (𝓡 3) ∞ (Function.invFunOn ι univ) (range ι) := by
  rintro _ ⟨x, rfl⟩
  exact (contMDiffAt_invFunOn isOpen_univ hinj.injOn (mem_univ x)
    (isLocalDiffeomorphAt_of_preserves hι ho x)).contMDiffWithinAt

end FurtherProofs.DInvariant.Skein.CoreTube
