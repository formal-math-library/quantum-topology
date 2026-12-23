/-
Charts of a 3-manifold that straighten a curve and carry its meridians.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Published2.FlatPair.Straightening

/-!
# Two notions of a straightening chart

The proofs on meridians use copies of `ℝ³` in an oriented 3-manifold whose vertical axis runs
forwards along a curve, together with the parameter of the curve (`Canon.IsMeridianChart`).  They
are the official straightening charts `Published2.FlatPair.IsStraightening`, for which the parameter
is only asked to exist.

## Main results

* `Published2.Links.Meridian.isMeridianChart_iff`: the charts with their parameter.
* `Published2.Links.Meridian.isStraightening_iff`: the charts.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Meridian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable {o : Manifold.Orientation I M} {K : Set M} {γ : ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Meridian charts.**  In every oriented manifold, possibly with boundary, a meridian chart of
the proofs with the parameter `s` is an official straightening chart whose third axis runs through
`γ` by the continuous increasing parameter `s`. -/
theorem isMeridianChart_iff {s : ℝ → ℝ} :
    Canon.IsMeridianChart o.toOther K γ φ s ↔ FlatPair.IsStraightening o K γ φ ∧
      Continuous s ∧ StrictMono s ∧ ∀ t, φ !₂[0, 0, t] = γ (s t) := by
  have ho : Canon.IsOrientationPreserving (Canon.standardOrientation 3) o.toOther φ ↔
      (Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_toOther_iff]
  constructor
  · intro h
    have hs := And.intro h.continuous_param (And.intro h.strictMono h.axis)
    exact ⟨⟨h.injective, h.localDiffeomorph, ho.1 h.oriented, h.mem_iff, s, hs⟩, hs⟩
  · rintro ⟨h, hsc, hs, ha⟩
    exact ⟨h.isLocalDiffeomorph, h.injective, ho.2 h.preserves, h.mem_iff, hs, hsc, ha⟩

/-- **Straightening charts.**  In every oriented manifold, possibly with boundary, the official
straightening charts of a set `K` along a curve `γ` are the meridian charts of the proofs, for a
suitable parameter. -/
theorem isStraightening_iff :
    FlatPair.IsStraightening o K γ φ ↔ ∃ s, Canon.IsMeridianChart o.toOther K γ φ s :=
  ⟨fun h => h.exists_param.imp fun _ hs => isMeridianChart_iff.2 ⟨h, hs⟩,
    fun ⟨_, h⟩ => (isMeridianChart_iff.1 h).1⟩

end Published2.Links.Meridian
