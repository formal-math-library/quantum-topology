/-
The 4-manifold of a framed link with its corners rounded smoothly.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.SmoothZeroTrace

/-!
# 2-handlebodies with smooth corners

The relation `Kirby.IsTwoHandlebody` asks of the corners of the handles only that they are rounded
continuously.  Here they are rounded smoothly, each as the corner of the 0-trace in
`Kirby.IsSmoothZeroTrace`, and then the 4-manifold of a framed link is determined up to
diffeomorphism.

## Main definitions

* `Kirby.IsSmoothTwoHandlebodyData o T φ g h`: the maps `φ`, `g`, `h` exhibit `(W, o)` as the ball
  with such a handle attached along each component of the tube `T`.
* `Kirby.IsSmoothTwoHandlebody L W o`: the oriented manifold `(W, o)` is the 2-handlebody of the
  framed link `L`, its corners rounded smoothly.

## Main results

* `Kirby.IsSmoothTwoHandlebody.isTwoHandlebody`: it is a 2-handlebody in the wider sense.
* `Kirby.isSmoothZeroTrace_iff`: the 0-trace of a knot is the 2-handlebody of the knot with framing
  zero.
-/

open scoped Manifold ContDiff Topology
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The maps `φ`, `g`, `h` exhibit `(W, o)` as the ball `B⁴` with a 2-handle `D² × D²` attached
along each component of the tube `T`, the corners rounded smoothly:

* the homeomorphism `φ` of the trace of `T` with `W` is `g` on the ball and `h i ∘ handlePoint` on
  the handle `i`, and `g` carries the standard orientation of the open ball to `o`;
* the ball is a smooth part of `W`: the map `g` is smooth with bijective differential at every
  point of the closed ball;
* near each handle `W` is a copy of the unit ball of `ℂ²` near the 2-handle that complements a
  solid ring `S¹ × D³` in it: near the points `handlePoint q` of that handle the map `h i` is smooth
  with bijective differential, up to and on the sphere, and carries neighbourhoods in the closed
  ball onto neighbourhoods in `W`. -/
def IsSmoothTwoHandlebodyData
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W)
    (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (h : Fin n → EuclideanSpace ℝ (Fin 4) → W) : Prop :=
  IsTwoHandlebodyData o T φ g (fun i => h i ∘ DualHandles.handlePoint) ∧
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
  ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
    ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
      IsLocalDiffeomorphWithinAt I (h i) (closedBall 0 1) p ∧
        Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p)

/-- The oriented manifold `(W, o)` is the 4-manifold obtained from `B⁴` by attaching 2-handles along
the framed link `L` in its boundary sphere, the corners rounded smoothly: `W` is smooth, and it is
the ball with a 2-handle attached along each component, as in `Kirby.IsSmoothTwoHandlebodyData`, by
a tube `T` of `L` such that the parallel `t ↦ T i (t, 1)` of each component has linking number with
it equal to its framing.

See more: sullivan-zhang-kirby-belts-categorified p.25
See more: hrw-kirby-color-khovanov p.6 -/
def IsSmoothTwoHandlebody
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (h : Fin n → EuclideanSpace ℝ (Fin 4) → W), IsSmoothTwoHandlebodyData o T φ g h

/-- **The 2-handlebody with smooth corners is a 2-handlebody** in the sense that asks only
continuity at the corners. -/
theorem IsSmoothTwoHandlebody.isTwoHandlebody
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
    (h : IsSmoothTwoHandlebody L W o) : IsTwoHandlebody L W o :=
  let ⟨hW, T, hlk, φ, g, _, hd, _⟩ := h
  ⟨hW, T, hlk, φ, g, _, hd⟩

section Knots

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {W : Type*}
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- With one component the data of a 2-handlebody with smooth corners are those of a 0-trace. -/
theorem isSmoothTwoHandlebodyData_fin_one {T : Knot.Tube K} {φ : Trace (attachingMap T) ≃ₜ W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {h : Fin 1 → EuclideanSpace ℝ (Fin 4) → W} :
    IsSmoothTwoHandlebodyData o T φ g h ↔ IsSmoothZeroTraceData o T φ g (h 0) := by
  unfold IsSmoothTwoHandlebodyData IsSmoothZeroTraceData
  rw [isTwoHandlebodyData_fin_one, Fin.forall_fin_one]

/-- **The 0-trace of a knot is the 2-handlebody of the knot with framing zero**, for smooth
corners. -/
theorem isSmoothZeroTrace_iff :
    IsSmoothZeroTrace K W o ↔ IsSmoothTwoHandlebody ⟨K, fun _ => 0⟩ W o := by
  refine and_congr_right fun _ => exists_congr fun T => ?_
  rw [Fin.forall_fin_one]
  refine and_congr_right fun _ => exists_congr fun φ => exists_congr fun g => ⟨?_, ?_⟩
  · rintro ⟨h, hd⟩
    exact ⟨fun _ => h, isSmoothTwoHandlebodyData_fin_one.2 hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨h 0, isSmoothTwoHandlebodyData_fin_one.1 hd⟩

end Knots

end Kirby

end
