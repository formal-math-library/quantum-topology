/-
Flows of connections of a coordinate model and their reading on domains of four-space.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Model
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Flows of connections

An anti-self-dual connection on a half cylinder in temporal gauge is a path `a t` of connections
with `N (∂ a / ∂ t) = -F a` in every coordinate system.  In the coordinates `(t, x)` of four-space it
is the connection form with no component along `t`.

## Main definitions

* `Gauge.CylinderDecay.velocity`: the derivative in time of a path of component tuples.
* `Gauge.CylinderDecay.Model.IsFlow`: flows of finite energy.
* `Gauge.CylinderDecay.fibBracket`: the bracket of the fibre as an invariant bracket.
* `Gauge.CylinderDecay.join`, `Gauge.CylinderDecay.timeOf`, `Gauge.CylinderDecay.placeOf`: the
  coordinates of four-space.
* `Gauge.CylinderDecay.cylinderForm`: a path of connection forms as a form on four-space.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace Gauge.CylinderDecay

/-- The derivative in time of a path of component tuples. -/
def velocity {ι : Type*} (a : ℝ → ι → Fin 3 → Coord → Fib) (t : ℝ) (γ : ι) (i : Fin 3)
    (x : Coord) : Fib :=
  deriv (fun s => a s γ i x) t

/-- A flow of finite energy on a coordinate model: a smooth path of connections for positive times
that solves `N (∂ a / ∂ t) = -F a` and has square integrable curvature on the product of the times
after one with every compact set of every coordinate system. -/
structure Model.IsFlow {ι : Type*} [Fintype ι] (Y : Model ι)
    (a : ℝ → ι → Fin 3 → Coord → Fib) : Prop where
  /-- The path is smooth in time and space together. -/
  smooth : ∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ)
  /-- The slices are connections. -/
  isConn : ∀ t > 0, Y.IsConn (a t)
  /-- The flow equation. -/
  eqn : ∀ t > 0, ∀ γ i, ∀ x ∈ Y.Q γ,
    weight (Y.N γ) (velocity a t γ) i x = -Gauge.CylinderDecay.curv (a t γ) i x
  /-- The energy is finite. -/
  finite : ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K →
    IntegrableOn (fun p : ℝ × Coord => ∑ i, ‖Gauge.CylinderDecay.curv (a p.1 γ) i p.2‖ ^ 2)
      (Ici 1 ×ˢ K) (volume.prod volume)

/-- The bracket of the fibre as an invariant bracket. -/
def fibBracket : InvariantBracket Fib where
  toCLM := br
  skew := br_swap
  invariant := inner_br_left
  leibniz := br_br

/-- The time coordinate of a point of four-space. -/
def timeOf : Space 4 →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

/-- The place coordinates of a point of four-space. -/
def placeOf : Space 4 →L[ℝ] Coord :=
  ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj i.succ

/-- The point of four-space with the given time and place. -/
def join (t : ℝ) (x : Coord) : Space 4 :=
  WithLp.toLp 2 (Fin.cons t x)

/-- The time of a point given by time and place. -/
@[simp]
theorem timeOf_join (t : ℝ) (x : Coord) : timeOf (join t x) = t :=
  rfl

/-- The place of a point given by time and place. -/
@[simp]
theorem placeOf_join (t : ℝ) (x : Coord) : placeOf (join t x) = x :=
  rfl

/-- A point of four-space is given by its time and place. -/
@[simp]
theorem join_timeOf_placeOf (p : Space 4) : join (timeOf p) (placeOf p) = p := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [join, timeOf, placeOf]

/-- The connection form on four-space of a path of connection forms, with no component along the
time. -/
def cylinderForm (b : ℝ → Fin 3 → Coord → Fib) (k : Fin 4) (p : Space 4) : Fib :=
  Fin.cases 0 (fun i => b (timeOf p) i (placeOf p)) k

/-- The part of four-space over the positive times and a set of places. -/
def cylinder (s : Set Coord) : Set (Space 4) :=
  {p | 0 < timeOf p ∧ placeOf p ∈ s}

/-- The part of four-space over the positive times and an open set is open. -/
theorem isOpen_cylinder {s : Set Coord} (hs : IsOpen s) : IsOpen (cylinder s) :=
  (isOpen_Ioi.preimage timeOf.continuous).inter (hs.preimage placeOf.continuous)

/-- The connection form of a smooth path is smooth. -/
theorem contDiffOn_cylinderForm {b : ℝ → Fin 3 → Coord → Fib} {s : Set Coord}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => b p.1 i p.2) (Ioi 0 ×ˢ s)) (k : Fin 4) :
    ContDiffOn ℝ ∞ (cylinderForm b k) (cylinder s) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact contDiffOn_const
  · exact (hb i).comp (timeOf.prod placeOf).contDiff.contDiffOn fun p hp => hp

/-- The component along the time vanishes. -/
@[simp]
theorem cylinderForm_zero (b : ℝ → Fin 3 → Coord → Fib) (p : Space 4) :
    cylinderForm b 0 p = 0 :=
  rfl

/-- The components along the places. -/
@[simp]
theorem cylinderForm_succ (b : ℝ → Fin 3 → Coord → Fib) (i : Fin 3) (p : Space 4) :
    cylinderForm b i.succ p = b (timeOf p) i (placeOf p) :=
  rfl

end Gauge.CylinderDecay

end
