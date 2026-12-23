/-
Two handles of a surface joined at the crossing of the first.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SurfaceHandles
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Handle slides

Let a surface have two disjoint handles.  Shrunk to a point, the second handle may be moved over the
surface to the crossing of two curves parallel to those of the first one.  In the surface itself
these two curves then go through the second handle, one along each of its circles, and no longer
meet.

## Main definitions

* `HandleCalculus.Gompf.wedgeEnd`: the end of the torus less the two circles of a handle.
* `HandleCalculus.Gompf.IsJoined`: a handle which goes through another one.
* `HandleCalculus.Gompf.firstCurve`, `HandleCalculus.Gompf.secondCurve`: the curves through the two
  handles.
* `HandleCalculus.Gompf.IsAnnulus`: annuli.
* `HandleCalculus.Gompf.annulusTube`: the circle tube about the core of an annulus.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (CircleModel)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The end of the torus less the two circles of the wedge: as `v` tends to `0` the point tends to
the wedge.  It is the inversion `v ↦ 1 / v` of the plane in the coordinates `tan (x / 2)` and
`tan (y / 2)`, where `x` and `y` are the angles from the point `(-1, -1)`. -/
def wedgeEnd (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)),
    Circle.exp (π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)))

/-- The part of the torus swept by the wedge when it is moved by the angle `r` along both circles,
less the crossing of the last wedge. -/
def strip (r : ℝ) : Set (Circle × Circle) :=
  {p | ∃ s ∈ Icc 0 r, p.1 = Circle.exp s ∨ p.2 = Circle.exp s} \ {(Circle.exp r, Circle.exp r)}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The handle `E` is `ε` near the wedge and goes through the handle `ε'` at the crossing of the
curves which are parallel to those of `ε` at the angle `r`.  It is kept off the set `C`. -/
structure IsJoined (o : Manifold.Orientation (𝓡 2) S) (C : Set S) (ε ε' E : Circle × Circle → S)
    (r : ℝ) : Prop where
  pos : 0 < r
  lt_one : r < 1
  eventuallyEq : ∀ p ∈ wedge, E =ᶠ[𝓝 p] ε
  isLocalDiffeomorphAt : ∀ p ∈ strip r, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ E p
  preservesAt : ∀ p ∈ strip r,
    (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt o E p
  injOn : InjOn E (strip r)
  notMem : ∀ p ∈ strip r, E p ∉ ε' '' wedge ∪ C
  eq_wedgeEnd : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
    E (Circle.exp (r + v 0), Circle.exp (r + v 1)) = ε' (wedgeEnd v)

open Classical in
/-- The curve through two joined handles which is parallel to the first circle of `E`. -/
def firstCurve (ε' E : Circle × Circle → S) (r : ℝ) (θ : Circle) : S :=
  if θ = Circle.exp r then ε' (1, -1) else E (θ, Circle.exp r)

open Classical in
/-- The curve through two joined handles which is parallel to the second circle of `E`. -/
def secondCurve (ε' E : Circle × Circle → S) (r : ℝ) (θ : Circle) : S :=
  if θ = Circle.exp r then ε' (-1, 1) else E (Circle.exp r, θ)

/-- A positive open embedding of the annulus in a surface. -/
structure IsAnnulus (o : Manifold.Orientation (𝓡 2) S) (A : Circle × ℝ → S) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ A
  injective : Injective A
  preserves : (Surface.circleOrientation.prod Manifold.lineOrientation).Preserves o A

/-- The circle tube about the core of the annulus `A` in a surface with the tube `t`. -/
def annulusTube {X : Type*} (t : S × EuclideanSpace ℝ (Fin 2) → X) (A : Circle × ℝ → S)
    (p : CircleModel) : X :=
  t (A (p.2, -p.1 2), !₂[p.1 0, p.1 1])

end HandleCalculus.Gompf
