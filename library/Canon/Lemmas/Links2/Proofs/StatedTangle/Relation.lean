/-
Bands along the framed curves of a stated tangle.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Curves

/-!
# Bands along the framed curves of a stated tangle

A stated tangle is given in one library by framed curves in `F × (0, 1)` and in the other by the
points of bands in `F × ℝ`.  Bands run along framed curves when the curves are their core lines
and the framing points nowhere away from the direction across the band.

## Main definitions

* `Published2.Links.StatedTangle.IsBandsOf α T`: the bands of `T` run along the curves of `α`, and
  the ends have the same states.
* `Published2.Links.StatedTangle.Represents α T`: the same up to isotopy.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed point `p` follows a band at a point of its core line, where `u` is the velocity
along the band and `v` the velocity across it: the points agree, and the framing vector does not
lie in the half plane of the vectors `x • u + y • v` with `y ≤ 0`. -/
def Follows (p : FramedPoint F) (z : F × ℝ) (u v : Vec3) : Prop :=
  p.proj = z ∧ ∀ x y : ℝ, p.vector = x • u + y • v → 0 < y

/-- The bands of `T` run along the framed curves of `α`: the curves are the core lines of bands
which make up `T`, the framing points nowhere away from the direction across the band, and the two
ends of a curve have the states of the two ends of its band. -/
def IsBandsOf (α : Canon.Skein.StatedTangle F) (T : StatedSurfaceTangle (𝓡∂ 2) F) : Prop :=
  ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
    T.1 = (bandSystemSet c a, bandEnds a fun j b => α.state (j, b)) ∧
    (∀ i t, Follows (α.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Follows (α.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0))

/-- Up to isotopy the bands of `T` run along the framed curves of `α`. -/
def Represents (α : Canon.Skein.StatedTangle F) (T : StatedSurfaceTangle (𝓡∂ 2) F) : Prop :=
  ∃ β T', α.IsIsotopic β ∧ IsBandsOf β T' ∧ StatedTangle.IsotopicB T' T

end Published2.Links.StatedTangle
