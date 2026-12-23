/-
The closed four-manifold of a triangle of surgeries, cut along a level, with smaller sides.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Shrink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelSum

/-!
# Smaller sides of a level

The closed four-manifold of a triangle of surgeries, cut along a level, is a sum of two sides along
a circle.  The sides keep their coordinates when they are made smaller.

## Main result

* `FurtherProofs.InstantonKnot.Circuit.IsLevelSum.shrink`
-/

open scoped Manifold ContDiff
open Set Manifold
open Kirby (ProjectivePlane)

namespace FurtherProofs.InstantonKnot

open Circuit

/-- Smaller sides keep their coordinates. -/
theorem Circuit.IsLevelSum.shrink {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] [IsManifold (𝓡 3) ∞ Y]
    [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [T2Space Y']
    {τ : Circle × ℂ → Y} {hτ : IsTube τ} {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {k : Fin 3}
    {c : ℝ → Circle} {M : Type*} [TopologicalSpace M] {a : M → Circuit hτ}
    {S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi} (h : IsLevelSum hτ χ k c a S)
    {b r : ℝ} (hb : S.size 0 ≤ b) (hb' : b < S.size 1) (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1)
    (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) :
    IsLevelSum hτ χ k c a (S.shrink hb hb' hr hr' hu) :=
  ⟨h.exists_apply_inner.imp fun _ hs p hp => hs p hp.1, h.exists_apply_inner_eq,
    fun hq => h.apply_outer_mem hq.1,
    h.exists_apply_outer.imp fun _ hl => hl.imp_right fun hl t z w hq => hl t z w hq.1,
    h.exists_apply_outer_eq.imp fun _ hm q hq => hm q hq.1⟩

end FurtherProofs.InstantonKnot
