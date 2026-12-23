/-
The boxes of a level set in the proofs are the charts adapted to the level.
-/
import Canon.Lemmas.Manifold.LevelBoxes
import Canon.Published2.LevelChart

/-!
# The boxes of a level set

The proofs about level sets use smooth parametrisations, the boxes, in which the function is a
constant plus the last coordinate.  Such a parametrisation is the inverse of a chart adapted to the
level, and the two induce the same chart of the level set.

## Main results

* `Published2.Links.LevelChart.isLevelBox_iff`: the boxes are the inverses of the adapted charts.
* `Published2.Links.LevelChart.chart_eq_levelSetChart`: the charts of the level set agree.
-/

open scoped Manifold ContDiff

namespace Published2.Links.LevelChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] {φ : M → ℝ} {c : ℝ}
  {B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M}

/-- A parametrisation is a box of a function at a level exactly when its inverse is a chart adapted
to this level. -/
theorem isLevelBox_iff :
    Manifold.IsLevelBox φ c B ↔ Published2.LevelChart.IsLevelChart (𝓡 (n + 1)) φ c B.symm := by
  constructor
  · intro h
    refine ⟨h.smooth_symm, h.smooth, fun x hx => ?_⟩
    have := h.apply_eq _ (B.map_target hx)
    rwa [B.right_inv hx] at this
  · intro h
    refine ⟨h.contMDiffOn_symm, h.contMDiffOn, fun p hp => ?_⟩
    have := h.apply_eq _ (B.map_source hp)
    rwa [B.left_inv hp] at this

/-- A box and its inverse, which is an adapted chart, induce the same chart of the level set, also
with the same values off its domain. -/
theorem chart_eq_levelSetChart (h : Manifold.IsLevelBox φ c B) (p : φ ⁻¹' {c}) :
    h.chart p = Published2.LevelChart.levelSetChart (isLevelBox_iff.1 h) p :=
  rfl

end Published2.Links.LevelChart
