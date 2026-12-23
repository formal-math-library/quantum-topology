/-
Band position of a Seifert surface in Euclidean 3-space.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.SkeinTriple

/-!
# Band position of a Seifert surface

A Seifert surface `F` of a link `L` in `ℝ³` is in *band position* for two components of `L` when,
in the cube of half-side `7` about the origin, it is the two flat half-planes `z = 0`, `|y| ≥ 1`,
bounded by the lines `y = ± 1`, which the two components run through in the direction of
increasing `x`, at constant speed.  A half-twisted band glued to the surface across the gap
`|y| < 1` then gives a Seifert surface of a link with one component less, and the two possible
half twists give the links `L₊`, `L₋` of a skein triple `(L₊, L₋, L)`.

## Main definitions

* `Knot.bandChart`: the map `(x, y, z) ↦ (x + y, (y - x) / smoothAbs (x + y), z)` of `ℝ³`, which
  carries the standard smoothing of the standard crossing to the two lines `z = 0`, `y = ± 1`.
* `Knot.cornerRegion`: the two regions of the plane `z = 0` cut off by the standard smoothing;
  the chart carries them onto the half-planes `z = 0`, `|y| ≥ 1`.
* `Knot.crossingBand σ`: the half-twisted band spanned by the standard crossing (`σ = 1`) or by
  its mirror image (`σ = -1`).
* `Knot.IsBandPosition L F i j`: the surface `F` bounded by `L` is in band position for the
  components `i` and `j`.
-/

open scoped Manifold

noncomputable section

namespace Knot

/-- The two corner regions of the standard smoothing: the points of the plane `z = 0` with
`|y - x| ≥ smoothAbs (x + y)`.  Their boundary is `Knot.smoothingArcs`. -/
def cornerRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ Skein.smoothAbs (p 0 + p 1) ≤ |p 1 - p 0|}

/-- The half-twisted band of the standard crossing (`σ = 1`) and of its mirror image
(`σ = -1`): with `u = x + y`, `v = y - x`, the points with `u hill v + σ z v = 0`,
`z² ≤ (hill v)²` and `u² ≤ v²`.  It is the union of the lines through the points
`(0, 0, σ τ hill s)`, `τ ∈ [-1, 1]`: the points `(u, v, z) = (- s τ, s, σ τ hill s)`.  For
`τ = 1` the line is `Knot.overArc` (`σ = 1`), for `τ = -1` it is `Knot.underArc`; the band
contains `Knot.cornerRegion`, where it is flat. -/
def crossingBand (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 + p 1) * Skein.hill (p 1 - p 0) + σ * p 2 * (p 1 - p 0) = 0 ∧
    p 2 ^ 2 ≤ Skein.hill (p 1 - p 0) ^ 2 ∧ (p 0 + p 1) ^ 2 ≤ (p 1 - p 0) ^ 2}

/-- The chart of the band position: `(x, y, z) ↦ (x + y, (y - x) / smoothAbs (x + y), z)`.  It
is a diffeomorphism of `ℝ³` that preserves the orientation and carries `Knot.cornerRegion` onto
the two half-planes `z = 0`, `|y| ≥ 1`. -/
def bandChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 + p 1, (p 1 - p 0) / Skein.smoothAbs (p 0 + p 1), p 2]

variable {n : ℕ}

/-- The surface `F` bounded by the link `L` is in *band position* for the components `i`, `j`:
in the cube of half-side `7` about the origin, `F` is the two half-planes `z = 0`, `|y| ≥ 1`,
the link is the two lines `z = 0`, `y = ± 1`, and the components `i` and `j` run through the
lines `y = 1` and `y = -1` in the direction of increasing `x`, with constant speeds. -/
structure IsBandPosition (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (i j : Fin n) : Prop where
  /-- In the cube the surface is the two half-planes. -/
  surface : F ∩ {p | ∀ k, |p k| ≤ 7} = {p | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7}
  /-- In the cube the link is the two edges. -/
  carrier : L.carrier ∩ {p | ∀ k, |p k| ≤ 7} = {p | p 2 = 0 ∧ |p 1| = 1 ∧ ∀ k, |p k| ≤ 7}
  /-- The component `i` runs along the edge `y = 1`. -/
  upper : ∃ a c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (-7 : ℝ) 7, L i (a + c * t) = !₂[t, 1, 0]
  /-- The component `j` runs along the edge `y = -1`. -/
  lower : ∃ b d : ℝ, 0 < d ∧ ∀ t ∈ Set.Icc (-7 : ℝ) 7, L j (b + d * t) = !₂[t, -1, 0]

/-- The surface `F` in band position with the half-twisted band of sign `σ` glued in: the union
of `F` and of the image under `Knot.bandChart` of the part of `Knot.crossingBand σ` in the
standard ball. -/
def bandSurface (F : Set (EuclideanSpace ℝ (Fin 3))) (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  F ∪ bandChart '' (crossingBand σ ∩ Skein.standardBall)

/-- The surface is contained in the surface with the band glued in. -/
theorem subset_bandSurface (F : Set (EuclideanSpace ℝ (Fin 3))) (σ : ℝ) : F ⊆ bandSurface F σ :=
  Set.subset_union_left

end Knot
