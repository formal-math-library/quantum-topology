/-
Two-handles attached along an annulus, and tubes adapted to a surface.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two-handles along a curve of a surface

A tube of a knot on the common surface of two pieces is a surface tube if its disc coordinate
reads the first piece as the closed lower and the second as the closed upper half plane, so that
its real diameters form an annulus `(t, x) ↦ U (t, x)` of the surface.  A two-handle is attached
to a piece `H` along such an annulus by a closed embedding `g` of `H` and one `d` of
`D² × [-1, 1]` which meet exactly in the annulus and the round part of the handle.

## Main definitions

* `FloerLinks.Greene.IsSurfaceTube`: a tube adapted to the two pieces.
* `FloerLinks.Greene.tubeAnnulus`: its annulus.
* `FloerLinks.Greene.IsHandleAttached`: a two-handle attached along an annulus.
* `FloerLinks.Greene.handleBoundary`: the new boundary.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The tube reads the first piece as the closed lower and the second one as the closed upper half
plane of its disc coordinate. -/
def IsSurfaceTube (H₁ H₂ : Set Y) (U : Knot.Tube K) : Prop :=
  ∀ (t : ℝ) (w : ℂ), (U 0 (t, w) ∈ H₁ ↔ w.im ≤ 0) ∧ (U 0 (t, w) ∈ H₂ ↔ 0 ≤ w.im)

/-- The annulus of the real diameters of a tube. -/
def tubeAnnulus (U : Knot.Tube K) (t x : ℝ) : Y :=
  U 0 (t, (x : ℂ))

end Tube

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- **A two-handle attached to `H` along the annulus `a`.** The piece `H` and the handle
`D² × [-1, 1]` are closed in the space; a point of `g` is one of `d` only on the annulus, where
`a (t, x)` is `(e^{it}, x)`. -/
structure IsHandleAttached (H : Set Y) (a : ℝ → ℝ → Y) (g : H → X)
    (d : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) : Prop where
  /-- The piece is embedded. -/
  isClosedEmbedding_piece : Topology.IsClosedEmbedding g
  /-- The handle is embedded. -/
  isClosedEmbedding_handle : Topology.IsClosedEmbedding d
  /-- The annulus is the round part of the handle. -/
  glue : ∀ (t : ℝ) (x : Icc (-1 : ℝ) 1) (y : H) (z : closedBall (0 : ℂ) 1),
    (y : Y) = a t x → (z : ℂ) = Circle.exp t → g y = d (z, x)
  /-- They meet nowhere else. -/
  meet : ∀ (y : H) (z : closedBall (0 : ℂ) 1) (x : Icc (-1 : ℝ) 1), g y = d (z, x) →
    ∃ t : ℝ, (y : Y) = a t x ∧ (z : ℂ) = Circle.exp t

/-- The new boundary of a piece with a two-handle: the old boundary outside the open annulus, and
the two discs `D² × {±1}`. -/
def handleBoundary (H : Set Y) (a : ℝ → ℝ → Y) (g : H → X)
    (d : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) : Set X :=
  g '' {y | (y : Y) ∈ frontier H ∧ ∀ t x : ℝ, |x| < 1 → (y : Y) ≠ a t x} ∪
    d '' {z | |(z.2 : ℝ)| = 1}

end FloerLinks.Greene

end
