/-
The stable and unstable sets of side flows are those of the definition for all vector fields.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Published3.Dynamics.StableSet

/-!
# Stable and unstable sets of side flows

The stable and unstable sets in the side `0 < h` of a three-manifold are the stable and unstable
sets of the vector field in the region `0 < h`, for all functions `h`, fields and points.
-/

open scoped Manifold

namespace Published3.Links.StableSet

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (h : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (p : N)

/-- The unstable set in the side `0 < h` is the unstable set in the region `0 < h`. -/
theorem unstableIn_eq :
    Canon.Sutured.unstableIn h X p =
      Published3.Dynamics.unstableSet (I := 𝓡 3) X {x | 0 < h x} p :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => and_left_comm

/-- The stable set in the side `0 < h` is the stable set in the region `0 < h`. -/
theorem stableIn_eq :
    Canon.Sutured.stableIn h X p =
      Published3.Dynamics.stableSet (I := 𝓡 3) X {x | 0 < h x} p :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => and_left_comm

end Published3.Links.StableSet
