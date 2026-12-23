/-
The ends of trajectories between generators with given representatives.
-/
import Canon.InstantonFloer.Admissible.Orientation

/-!
# Ends of trajectories

A trajectory from the generator `x` to the generator `y` ends at a connection on the bundle of the
representative of `x` that is isomorphic to the representative of `y`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

namespace InstantonFloer.Admissible.OrientationData

/-- The ends of trajectories, for given representatives. -/
theorem isEnd_iff_of_rep_eq {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {w : Set M}
    {a : FloerData o w} {d : OrientationData a} {x y : a.CriticalClass}
    {c c' : MarkedConnection a.atlas univ w} (hx : d.rep x = c) (hy : d.rep y = c')
    {τ : FrameZeroForm a.atlas} {β : FrameOneForm a.atlas} :
    d.IsEnd x y τ β ↔ ∃ h : c.bundle.IsConnection β,
      c'.IsIso ⟨c.bundle, β, h, c.spin, c.isMarking⟩ τ := by
  subst hx hy
  rfl

end InstantonFloer.Admissible.OrientationData
