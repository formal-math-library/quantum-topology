/-
Cuts of the sphere along parallels and along discs.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs

/-!
# Cuts of the sphere with marked points on a meridian

The sphere marked at its poles and at points of one meridian is cut along a parallel or along the
boundary of a disc.

## Main definitions

* `LevelVacua.IsParallelCut`: the glueing data of a cut along a parallel.
* `LevelVacua.IsDiscCut`: the glueing data of a cut along the boundary of a disc.
-/

noncomputable section

open BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks

namespace LevelVacua

variable {M M₁ M₂ : Finset ℝ}

/-- The sphere is cut along the parallel of colatitude `π c`: the first piece lies beyond it, the
second one before it, and the colatitudes are stretched. -/
def IsParallelCut (c : ℝ) {k : _}
    (G : ((meridianSphere M₁).union (meridianSphere M₂)).Glueing (sumInl _ _ (northPoint 0 _ _))
      (sumInr _ _ (southPoint 0 _ _)) k (meridianSphere M)) : Prop :=
  (∀ t s, c < t → t ≤ 1 →
      G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[(t - c) / (1 - c), s])) ∧
    (∀ t s, 0 ≤ t → t < c → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[t / c, s])) ∧
    Set.range G.seam = {y | ∃ s, y = sphPt !₂[c, s]}

/-- The sphere is cut along the boundary of a disc in the square `(a, b) × (0, 1)`. -/
def IsDiscCut (κ : CapModel) (a b L : ℝ) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : (meridianSphere M₁).points} {k : _}
    (G : ((meridianSphere M₁).union (κ.sphere P)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point P)) k (meridianSphere M)) : Prop :=
  p.1 = sphPt !₂[(a + b) / 2, 1 / 2] ∧ ∃ (N : Finset ℝ) (φ : CapChart (meridianSphere N)),
    (∀ x, φ.toFun x = sphPt (squareChart a b L x)) ∧ G.collapse = φ.collapse κ ∧
      Set.range G.seam = φ.toFun '' Metric.sphere 0 1

end LevelVacua

end
