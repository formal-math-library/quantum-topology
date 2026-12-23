/-
Closed four-manifolds as four-manifolds without ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed four-manifolds

A closed four-manifold with a bundle is one whose system of ends is empty.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.noEnds F`: the empty system of ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A closed four-manifold has no ends. -/
def QuaternionBundle.noEnds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {T : MetricFrame I M 4}
    (F : QuaternionBundle T) : F.Ends (Empty.elim : Empty → SliceDatum (𝓡 3)) Empty.elim where
  endAt k := k.elim
  sign_mul_self k := k.elim
  time _ := 0
  isEndSystem :=
    { contMDiff := contMDiff_const
      isCompact_le := fun R => (isClosed_le continuous_const continuous_const).isCompact
      apply_map := fun k => k.elim
      iUnion_target := by simp
      disjoint := fun k => k.elim }

end FurtherProofs.InstantonKnot
