/-
Smoothing position of a surface, and the links with a crossing in the standard ball.
-/
import Canon.Lemmas.Knot.CrossingBand.Level

/-!
# Smoothing position

A surface bounded by a link is in *smoothing position* when, in the standard ball, it is the
corner region of the standard smoothing and the link is the standard smoothing, run through at
constant speeds.  This is band position (`Knot.IsBandPosition`) seen through the chart
`Knot.bandChart`.  In smoothing position the two arcs of the smoothing can be replaced by the
two strands of the standard crossing, or by their mirror images; `Knot.IsCrossingOf` records
what the resulting link is.

## Main definitions

* `Knot.IsSmoothingPosition L F i j`: the surface `F` bounded by `L` is in smoothing position
  for the components `i` and `j`.
* `Knot.IsCrossingOf σ L K k a₁ a₂ c`: the link `K` is `L` with the standard crossing (`σ = 1`)
  or its mirror image (`σ = -1`) in place of the standard smoothing.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {n : ℕ}

/-- The surface `F` bounded by the link `L` is in *smoothing position* for the components `i`,
`j`: in the standard ball, `F` is the corner region of the standard smoothing, the link is the
standard smoothing, and the components `i` and `j` run through its two arcs
`((t - k) / 2, (t + k) / 2, 0)` and `((t + k) / 2, (t - k) / 2, 0)`, `k = smoothAbs t`, with
constant speeds in the parameter `t = x + y`. -/
structure IsSmoothingPosition (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (i j : Fin n) : Prop where
  /-- In the ball the surface is the corner region. -/
  surface : F ∩ Skein.standardBall = cornerRegion ∩ Skein.standardBall
  /-- In the ball the link is the standard smoothing. -/
  carrier : L.carrier ∩ Skein.standardBall = smoothingArcs ∩ Skein.standardBall
  /-- The component `i` runs along the arc from the negative `x`-axis to the positive `y`-axis. -/
  upper : ∃ a c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-3 : ℝ) 3, L i (a + c * t) =
    !₂[(t - Skein.smoothAbs t) / 2, (t + Skein.smoothAbs t) / 2, 0]
  /-- The component `j` runs along the arc from the negative `y`-axis to the positive `x`-axis. -/
  lower : ∃ b d : ℝ, 0 < d ∧ ∀ t ∈ Icc (-3 : ℝ) 3, L j (b + d * t) =
    !₂[(t + Skein.smoothAbs t) / 2, (t - Skein.smoothAbs t) / 2, 0]

/-- The link `K` is the link `L` with its standard smoothing in the standard ball replaced by
the standard crossing (`σ = 1`) or its mirror image (`σ = -1`), the two strands lying on the
component `k` of `K`: that component runs through the strands `(t, 0, σ hill t)` and
`(0, t, -σ hill t)` at the speed `c`; in the ball `K` is the edge of the band, outside it is
`L`; and at every common point `K` and `L` have the same direction. -/
structure IsCrossingOf (σ : ℝ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2))
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (k : Fin (n + 1)) (a₁ a₂ c : ℝ) :
    Prop where
  /-- The component `k` runs through the upper strand. -/
  overStrand : ∀ t ∈ Icc (-3 : ℝ) 3, K k (a₁ + c * t) = !₂[t, 0, σ * Skein.hill t]
  /-- The component `k` runs through the lower strand. -/
  underStrand : ∀ t ∈ Icc (-3 : ℝ) 3, K k (a₂ + c * t) = !₂[0, t, -(σ * Skein.hill t)]
  /-- In the ball the link is the edge of the band. -/
  inter : K.carrier ∩ Skein.standardBall = crossingEdge σ ∩ Skein.standardBall
  /-- Outside the ball the link is `L`. -/
  sdiff : K.carrier \ Skein.standardBall = L.carrier \ Skein.standardBall
  /-- At common points the two links have the same direction. -/
  direction : ∀ k' s i u, K k' s = L i u → ∃ r : ℝ, 0 < r ∧ deriv (K k') s = r • deriv (L i) u

end Knot
