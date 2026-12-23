/-
The Seifert genus of a knot in the 3-sphere is the least genus of its Seifert surfaces.
-/
import Canon.Knot.SeifertGenus
import Canon.Lemmas.Knot.SeifertExistence

/-!
# The Seifert genus is a minimum

## Main results

* `Knot.isLeast_seifertGenus`.
-/

open scoped Manifold

namespace Knot

/-- **The Seifert genus `Knot.seifertGenus` of a knot in the 3-sphere is the least genus of its
Seifert surfaces**, of which there is at least one. -/
theorem isLeast_seifertGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsLeast {g | ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0} (seifertGenus K) := by
  obtain ⟨F, hF⟩ := exists_isSeifertSurface_sphere K
  exact ⟨exists_isSeifertSurface_genus hF, fun g => Nat.sInf_le⟩

end Knot
