/-
Surfaces in space-time that lie over moving curves in the plane, at a height that does not move.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Directed
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeSurface

/-!
# Surfaces over moving curves in the plane

The smoothings of a link diagram and the saddles between them can be put at one height over the
plane: their vertical projections are the zero sets of functions on the plane, which depend on one
time for each crossing, and the height over a point of the plane is the same at all times.

## Main definitions

* `FurtherProofs.SingularCube.PlaneCurve`: the functions that describe such curves.
* `FurtherProofs.SingularCube.PlaneCurve.velocity`: a vector field along them.
* `FurtherProofs.SingularCube.edgeTime`: the times of the crossings between two smoothings.
* `FurtherProofs.SingularCube.IsPlaneModel`: the functions describe the smoothings and the saddles
  of a link diagram.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- Curves in space that move with the times `τ i`: the points over the zeros of `equation τ` at the
height `height`.  The function `rate τ` is the derivative of the equation when the times run. -/
structure PlaneCurve (ι : Type*) where
  /-- The equation of the vertical projection at given times. -/
  equation : (ι → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- The derivative of the equation in the direction of the times. -/
  rate : (ι → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- The height over a point of the plane. -/
  height : EuclideanSpace ℝ (Fin 2) → ℝ

variable {ι : Type*}

/-- The vector whose horizontal part is the gradient of the equation after a quarter turn to the
right, and whose vertical part is the rate. -/
def PlaneCurve.velocity (C : PlaneCurve ι) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ (C.equation τ) x (EuclideanSpace.single 1 1),
    -fderiv ℝ (C.equation τ) x (EuclideanSpace.single 0 1), C.rate τ x]

/-- The times of the crossings at the time `t` between the smoothings `v` and `u`: the time runs at
the crossings where the smoothing changes, and it stands at `0` at the other crossings with
smoothing `1` and at `1` at those with smoothing `0`. -/
def edgeTime (v u : ι → ZMod 3) (t : ℝ) (i : ι) : ℝ :=
  if v i = u i then (if v i = 1 then 0 else 1) else t

/-- The curves `C` describe the smoothings of the link `K` in the charts `φ i` and the saddles
between them, with the checkerboard colouring `c` and its signs `σ i`; the set `S i` is the part of
the plane where the curves change with the time of the crossing `i`.  The vector field `side` in
space is upwards far away, and the velocity of the curves is nowhere opposite to it. -/
structure IsPlaneModel [Fintype ι] {n : ℕ}
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ)
    (C : PlaneCurve ι) (side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : ι → Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  contDiff_equation : ContDiff ℝ ∞ (Function.uncurry C.equation)
  contDiff_rate : ContDiff ℝ ∞ (Function.uncurry C.rate)
  contDiff_height : ContDiff ℝ ∞ C.height
  contDiff_side : ContDiff ℝ ∞ side
  exists_far : ∃ R e : ℝ, e ≠ 0 ∧ (∀ x, R ≤ ‖x‖ → (∀ τ, C.equation τ x = e) ∧ C.height x = 0) ∧
    ∀ p, R ≤ ‖p‖ → side p = EuclideanSpace.single 2 1
  clamp : ∀ τ, C.equation (fun i => max (1 / 8) (min (7 / 8) (τ i))) = C.equation τ ∧
    C.rate (fun i => max (1 / 8) (min (7 / 8) (τ i))) = C.rate τ
  hasDerivAt : ∀ (v u : ι → ZMod 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
    HasDerivAt (fun s => C.equation (edgeTime v u s) x) (C.rate (edgeTime v u t) x) t
  congr : ∀ (τ τ' : ι → ℝ) (x : EuclideanSpace ℝ (Fin 2)), (∀ i, x ∈ S i → τ i = τ' i) →
    C.equation τ =ᶠ[𝓝 x] C.equation τ' ∧ C.rate τ x = C.rate τ' x
  isClosed : ∀ i, IsClosed (S i)
  mem_ball : ∀ (i : ι) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)), Diagram.vertProj p ∈ S i →
    C.equation τ (Diagram.vertProj p) = 0 → p 2 = C.height (Diagram.vertProj p) →
      p ∈ φ i '' ball 0 1
  side_ne_zero : ∀ p, side p ≠ 0
  velocity_ne : ∀ (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)),
    C.equation τ (Diagram.vertProj p) = 0 → p 2 = C.height (Diagram.vertProj p) →
      ∀ r : ℝ, 0 ≤ r → C.velocity τ (Diagram.vertProj p) ≠ -(r • side p)
  mem_iff : ∀ v u : ι → ZMod 3, (∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2) →
    ∀ (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ), (p, t) ∈ edgeSurface K φ v u ↔
      C.equation (edgeTime v u t) (Diagram.vertProj p) = 0 ∧ p 2 = C.height (Diagram.vertProj p)
  directed : ∀ v : ι → ZMod 3, (∀ i, v i ≠ 2) → ∀ {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      L.carrier = smoothing K φ v → ∀ k s, IsDirectedAt c φ σ (L k) 1 s → ∃ a > (0 : ℝ),
        Diagram.vertProj (deriv (L k) s) =
          a • Diagram.vertProj (C.velocity (edgeTime v v 0) (Diagram.vertProj (L k s)))

end FurtherProofs.SingularCube
