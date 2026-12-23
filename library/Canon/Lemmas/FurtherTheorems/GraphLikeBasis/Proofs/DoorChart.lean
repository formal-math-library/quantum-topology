/-
Charts at a hole of a cut cylinder next to a banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowLevels

/-!
# Charts at a hole

The cylinder over a surface is cut into a part at its incoming and a part at its outgoing end.  The
outgoing part passes through a hole of the incoming one, below the lines over a banded point.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsDoorChart`: coordinates of the cylinder round such a hole.
-/

noncomputable section

open BordismB Set WRT
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- The map `Φ` gives **coordinates round the hole at the banded point `i`**: the cylinder is the
union of the part `D` at the incoming end and the part `C` at the outgoing end.  In the coordinates
the hole is the solid cylinder over the unit disc about `(3, 0)`.  The lines of the cylinder over
the banded point lie in the middle of the slab of the heights `0` to `1`, and their levels are given
by the decreasing function `τ` of the second coordinate. -/
structure IsDoorChart {S : ExtendedSurface} (P : BandedPoints S) (i : Fin P.count)
    (D C : Set (cylinder S.surface).carrier) (Φ : Space → (cylinder S.surface).carrier)
    (τ : ℝ → ℝ) (d : ℝ) : Prop where
  /-- The coordinates are an orientation preserving open embedding. -/
  isPositiveEmbedding : IsPositiveEmbedding (cylinder S.surface).toOther.orientation
    ((cylinder S.surface).toOtherDiffeomorph ∘ Φ)
  /-- They stay away from both ends. -/
  level_mem : ∀ p, ((cylinderDiffeomorph S.surface (Φ p)).1 : ℝ) ∈ Ioo (0 : ℝ) 1
  /-- Inside the slab the points round the hole and above it belong to the incoming part. -/
  notMem_right : ∀ p : Space, p 2 ∈ Icc d (1 - d) → |p 0 - 3| ≤ 3 / 2 → -(3 / 2) ≤ p 1 →
    1 + d ≤ (p 0 - 3) ^ 2 + p 1 ^ 2 → Φ p ∉ C
  /-- The points over the hole, outside the slab and far below belong to the outgoing part. -/
  notMem_left : ∀ p : Space,
    ((p 0 - 3) ^ 2 + p 1 ^ 2 ≤ 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2 ∨ p 1 ≤ -(11 / 2)) → Φ p ∉ D
  /-- The levels go down. -/
  strictAnti : StrictAnti τ
  /-- They are smooth. -/
  contDiff : ContDiff ℝ ∞ τ
  /-- They fill an interval that stays away from the ends. -/
  exists_range_eq : ∃ a b, 0 < a ∧ b < 1 ∧ range τ = Ioo a b
  /-- The lines over the banded point are straight. -/
  line : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v : ℝ,
    ((cylinderDiffeomorph S.surface (Φ !₂[3 + 3 / 2 * s, v, 1 / 2])).1 : ℝ) = τ v ∧
    (cylinderDiffeomorph S.surface (Φ !₂[3 + 3 / 2 * s, v, 1 / 2])).2 = P.interval i s
  /-- No other points of the coordinates lie over the banded point. -/
  eq_of_interval : ∀ p : Space, ∀ s ∈ Icc (-1 : ℝ) 1,
    (cylinderDiffeomorph S.surface (Φ p)).2 = P.interval i s → p 0 = 3 + 3 / 2 * s ∧ p 2 = 1 / 2
  /-- The lines over the banded point run through the incoming part above the hole and through the
  outgoing part far below it. -/
  stem : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (cylinder S.surface).carrier,
    (cylinderDiffeomorph S.surface z).2 = P.interval i s →
      (((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ τ (3 / 2) → z ∉ C) ∧
      (τ (-(11 / 2)) ≤ ((cylinderDiffeomorph S.surface z).1 : ℝ) → z ∉ D)

end FurtherTheorems.GraphLikeBasis

end
