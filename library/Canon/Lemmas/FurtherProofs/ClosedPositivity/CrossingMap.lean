/-
The map drawn on an oriented surface by two transverse systems of simple closed curves.
-/
import Canon.Lemmas.Goldman.Diagram.Chart
import Canon.Lemmas.FurtherProofs.ClosedPositivity.LabelledStates
import Canon.Lemmas.Surface.NormalCurve

/-!
# The crossings of two systems of curves and the circles of a state

Two systems `x` and `y` of disjoint simple closed curves of an oriented surface which meet
transversely draw a map on the surface.  Its vertices are the crossings, and each of them has four
darts, numbered `0, 1, 2, 3` counterclockwise, the even ones on `x` and the odd ones on `y`.  A
state smooths every crossing in one of the two ways and turns the two systems into disjoint
circles, which run along the edges of the map.

## Main definitions

* `FurtherProofs.ClosedPositivity.IsTransversePair x y`: two systems of curves that meet
  transversely.
* `FurtherProofs.ClosedPositivity.CrossingMap o x y C`: their crossings, darts and edges.
* `FurtherProofs.ClosedPositivity.CrossingMap.walk`: the closed curve along the edges of a
  circle of a state.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherProofs.ClosedPositivity

/-- The closed curve of period one which runs through the arcs `Q d`, `Q (σ d)`, `Q (σ² d)`, …
of the orbit of `d` under the permutation `σ`, each of them given over `[0, 1]`. -/
def orbitLoop {H X : Type*} (σ : Equiv.Perm H) (Q : H → ℝ → X) (d : H) (u : ℝ) : X :=
  Q ((σ ^ ⌊Function.minimalPeriod σ d * u⌋) d) (Int.fract (Function.minimalPeriod σ d * u))

/-- Two closed curves of period one are freely homotopic, the second one being run forwards or
backwards. -/
def UnorientedHomotopic {X : Type*} [TopologicalSpace X] (γ δ : ℝ → X) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun u => δ (ε * u)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ}

/-- The curves of the two systems `x` and `y` are simple closed curves, disjoint in each system,
and wherever a curve of `x` meets a curve of `y` their velocities are independent. -/
structure IsTransversePair (x : Fin m → ℝ → F) (y : Fin n → ℝ → F) : Prop where
  /-- The first system. -/
  left : IsCurveSystem x
  /-- The second system. -/
  right : IsCurveSystem y
  /-- The two systems meet transversely. -/
  transverse : ∀ i t j t', x i t = y j t' → LinearIndependent ℝ
    ![Goldman.pathVelocity (𝓡∂ 2) (x i) t, Goldman.pathVelocity (𝓡∂ 2) (y j) t']

/-- The crossings of two systems of curves `x` and `y`, indexed by `C`. -/
structure Crossings (x : Fin m → ℝ → F) (y : Fin n → ℝ → F) (C : Type*) where
  /-- The curve of `x` through a crossing, and the time. -/
  upper : C → Fin m × ℝ
  /-- The curve of `y` through a crossing, and the time. -/
  lower : C → Fin n × ℝ
  /-- The two curves meet in the crossing. -/
  meet : ∀ c, x (upper c).1 (upper c).2 = y (lower c).1 (lower c).2
  /-- Different crossings are different points. -/
  injective : Function.Injective fun c => x (upper c).1 (upper c).2
  /-- Every common point is a crossing. -/
  exists_eq : ∀ i t j t', x i t = y j t' → ∃ c, x (upper c).1 (upper c).2 = x i t

namespace Crossings

variable {x : Fin m → ℝ → F} {y : Fin n → ℝ → F} {C : Type*}

/-- The point of a crossing. -/
def point (K : Crossings x y C) (c : C) : F :=
  x (K.upper c).1 (K.upper c).2

/-- The sign of a crossing: whether `y` crosses `x` from right to left. -/
def sign (o : Manifold.Orientation (𝓡∂ 2) F) (K : Crossings x y C) (c : C) : ℝ :=
  Goldman.crossSign o (K.point c)
    (Goldman.pathVelocity (𝓡∂ 2) (x (K.upper c).1) (K.upper c).2)
    (Goldman.pathVelocity (𝓡∂ 2) (y (K.lower c).1) (K.lower c).2)

/-- The curve which leaves a crossing along one of its darts.  The darts `0` and `2` run forwards
and backwards along `x`; of the two directions of `y` the dart `1` has the one to the left
of `x`. -/
def ray (o : Manifold.Orientation (𝓡∂ 2) F) (K : Crossings x y C) (d : C × ZMod 4) : ℝ → F :=
  (![fun u => x (K.upper d.1).1 ((K.upper d.1).2 + u),
    fun u => y (K.lower d.1).1 ((K.lower d.1).2 + K.sign o d.1 * u),
    fun u => x (K.upper d.1).1 ((K.upper d.1).2 - u),
    fun u => y (K.lower d.1).1 ((K.lower d.1).2 - K.sign o d.1 * u)] : Fin 4 → ℝ → F) d.2

end Crossings

/-- The map drawn by two systems of curves `x` and `y`: their crossings `C`, and for every dart the
other end of its edge. -/
structure CrossingMap (o : Manifold.Orientation (𝓡∂ 2) F) (x : Fin m → ℝ → F)
    (y : Fin n → ℝ → F) (C : Type*) extends Crossings x y C where
  /-- The other end of the edge of a dart. -/
  e : C × ZMod 4 → C × ZMod 4
  /-- The length of the edge of a dart, in the time of its curve. -/
  len : C × ZMod 4 → ℝ
  /-- The two ends of an edge correspond. -/
  e_e : Function.Involutive e
  /-- Edges have positive length. -/
  len_pos : ∀ d, 0 < len d
  /-- The edge of the other end is the same edge, run backwards. -/
  ray_e : ∀ d u, toCrossings.ray o (e d) u = toCrossings.ray o d (len d - u)
  /-- There is no crossing inside an edge. -/
  ray_ne : ∀ d u, 0 < u → u < len d → ∀ c, toCrossings.ray o d u ≠ toCrossings.point c

namespace CrossingMap

variable {o : Manifold.Orientation (𝓡∂ 2) F} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F} {C : Type*}

/-- The edge of a dart, from its crossing to the crossing at the other end, over `[0, 1]`. -/
def edge (M : CrossingMap o x y C) (d : C × ZMod 4) (u : ℝ) : F :=
  M.ray o d (M.len d * u)

/-- The next dart on the circle of the state `s`: along the edge, and from its other end to the dart
which the smoothing joins to it. -/
def next (M : CrossingMap o x y C) (s : C → Bool) : Equiv.Perm (C × ZMod 4) :=
  (M.e_e.toPerm M.e).trans (Function.Involutive.toPerm (arc s) (arc_arc s))

/-- The closed curve which runs along the edges of the circle of the state `s` through the dart
`d`, beginning with the edge of `d`. -/
def walk (M : CrossingMap o x y C) (s : C → Bool) (d : C × ZMod 4) : ℝ → F :=
  orbitLoop (M.next s) M.edge d

/-- The closed curves of a state: its circles through crossings, and the curves of the two
systems without crossings. -/
abbrev Circle (M : CrossingMap o x y C) (s : C → Bool) : Type _ :=
  Quotient (circle M.e s) ⊕
    {i : Fin m // ∀ c, (M.upper c).1 ≠ i} ⊕ {j : Fin n // ∀ c, (M.lower c).1 ≠ j}

/-- The closed curve `γ` is freely homotopic to the closed curve `κ` of the state `s`, run
forwards or backwards. -/
def Represents (M : CrossingMap o x y C) (s : C → Bool) (κ : M.Circle s) (γ : ℝ → F) : Prop :=
  match κ with
  | .inl q => ∀ d, Quotient.mk _ d = q → UnorientedHomotopic γ (M.walk s d)
  | .inr (.inl i) => UnorientedHomotopic γ (x i)
  | .inr (.inr j) => UnorientedHomotopic γ (y j)

end CrossingMap

end FurtherProofs.ClosedPositivity
