import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits
import Mathlib.Topology.CompactOpen

/-!
# The topology of the homotopy fixed point spaces

The compact-open topology of the homotopy fixed point spaces makes evaluation along a path of
`EG` jointly continuous, as pointwise convergence does not.
-/

universe u

namespace FoundationalLemmas.HomotopyFixedPoints

open scoped unitInterval

/-- Evaluation of homotopy fixed points along a path of `EG` is jointly continuous in the point
and in time. -/
theorem continuous_apply_path {G : Type u} [Group G] [TopologicalSpace G] (X : GSpectrum.{u} G)
    (n : ℕ) (γ : C(I, MilnorJoin G)) :
    Continuous fun p : X.preHomotopyFixedPoints.space n × I => p.1.1 (γ p.2) := by
  have h : Continuous fun f : X.preHomotopyFixedPoints.space n =>
      (f.1.comp γ : C(I, X.space n)) :=
    (ContinuousMap.continuous_precomp γ).comp continuous_subtype_val
  exact continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)

end FoundationalLemmas.HomotopyFixedPoints
