/-
The 0-trace of a knot with its corner rounded smoothly.
-/
import Canon.Kirby.ZeroTrace
import Canon.Lemmas.Kirby.DualHandles.Handle

/-!
# The 0-trace with a smooth corner

The relation `Kirby.IsZeroTrace` asks of the corner of the handle only that it is rounded
continuously.  Here the corner is rounded smoothly, and then the trace is determined up to
diffeomorphism.

The unit ball of `ℂ²` is the union of a solid ring `S¹ × D³` and a 2-handle, whose coordinates are
the map `Kirby.DualHandles.handlePoint` of `D² × D²`: the boundary of the ring leaves the sphere
smoothly along the torus `∂D² × ∂D²`, so the corner of this handle is rounded.  A 2-handle is
attached to another ball in the same way, with a tube of the knot in the place of the ring.  This
is one of the usual ways to round the corner, for which a handle attached to the ring gives back
the round ball.

## Main definitions

* `Kirby.IsSmoothZeroTraceData o T φ g h`: the maps `φ`, `g`, `h` exhibit `(W, o)` as the ball with
  such a handle attached along the tube `T`.
* `Kirby.IsSmoothZeroTrace K W o`: the oriented manifold `(W, o)` is the 0-trace of the knot `K`,
  its corner rounded smoothly.

## Main results

* `Kirby.IsSmoothZeroTrace.isZeroTrace`: it is a 0-trace in the wider sense.
-/

open scoped Manifold ContDiff Topology
open Metric

noncomputable section

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The maps `φ`, `g`, `h` exhibit `(W, o)` as the ball `B⁴` with a 2-handle `D² × D²` attached
along the tube `T`, the corner rounded smoothly:

* the homeomorphism `φ` of the trace of `T` with `W` is `g` on the ball and `h ∘ handlePoint` on
  the handle, and `g` carries the standard orientation of the open ball to `o`;
* the ball is a smooth part of `W`: the map `g` is smooth with bijective differential at every
  point of the closed ball;
* near the handle `W` is a copy of the unit ball of `ℂ²` near the 2-handle that complements a solid
  ring `S¹ × D³` in it: near the points `handlePoint q` of that handle the map `h` is smooth with
  bijective differential, up to and on the sphere, and carries neighbourhoods in the closed ball
  onto neighbourhoods in `W`. -/
def IsSmoothZeroTraceData {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
    (g h : EuclideanSpace ℝ (Fin 4) → W) : Prop :=
  IsZeroTraceData o T φ g (h ∘ DualHandles.handlePoint) ∧
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
  ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
    ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
      IsLocalDiffeomorphWithinAt I h (closedBall 0 1) p ∧
        Filter.map h (𝓝[closedBall 0 1] p) = 𝓝 (h p)

/-- The oriented manifold `(W, o)` is the **0-trace** `X₀(K)` of the knot `K` of the three-sphere,
its corner rounded smoothly: `W` is smooth, and it is the ball `B⁴` with a 2-handle `D² × D²`
attached, as in `Kirby.IsSmoothZeroTraceData`, along a tube `T` of `K` whose parallel
`t ↦ T 0 (t, 1)` has linking number `0` with `K`.

It is the ball with a 2-handle of framing zero whose corner is straightened in collar coordinates:
`Kirby.isRoundedZeroTrace_iff`.  It exists for every knot (`Kirby.exists_isSmoothZeroTrace`) and is
unique up to orientation-preserving diffeomorphism
(`Kirby.IsSmoothZeroTrace.orientedDiffeomorphic`).

See more: beke-hayden-tour-dimension-four p.24
See more: piccirillo-conway-knot-not p.2 -/
def IsSmoothZeroTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
    ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g h : EuclideanSpace ℝ (Fin 4) → W),
      IsSmoothZeroTraceData o T φ g h

/-- **The 0-trace with a smooth corner is a 0-trace** in the sense that asks only continuity at
the corner. -/
theorem IsSmoothZeroTrace.isZeroTrace {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} (h : IsSmoothZeroTrace K W o) :
    IsZeroTrace K W o :=
  let ⟨hW, T, hlk, φ, g, _, hd, _⟩ := h
  ⟨hW, T, hlk, φ, g, _, hd⟩

end Kirby

end
