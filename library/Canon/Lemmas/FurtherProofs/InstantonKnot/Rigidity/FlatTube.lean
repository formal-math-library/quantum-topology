/-
Flat tubes about circles in four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OneGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeModel
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport

/-!
# Flat tubes

A tube about a circle in a four-manifold is flat if it has coordinates in `ℝ × ℝ³`, periodic in the
first variable, whose frame is a constant multiple of a gauge.  A part of the tube near the axis may
be missing.  The circles parallel to the axis give a term of the equation of anti-self-duality: its
direction at a point is the axis of the holonomy around the circle through this point.

## Main definitions

* `FurtherProofs.InstantonKnot.FlatTube T ℓ c σ ρ`: a flat tube with the period `ℓ` and the scale
  `c`, between the distances `σ` and `ρ` from the axis in the coordinates.
* `FurtherProofs.InstantonKnot.QuaternionBundle.alongCurve`: a connection along a curve.
* `FurtherProofs.InstantonKnot.FlatTube.holonomy`: the holonomy around the parallel circles.
* `FurtherProofs.InstantonKnot.FlatTube.circleTerm`: the term.
-/

open scoped Manifold ContDiff Quaternion Laplacian
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The basis of the space of the coordinates of a tube. -/
def tubeVec : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) :=
  Fin.cons (1, 0) fun i => (0, EuclideanSpace.single i 1)

/-- The part of the space of the coordinates between the distances `σ` and `ρ` from the axis. -/
def tubeDomain (σ ρ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {v | σ < ‖v.2‖ ∧ ‖v.2‖ < ρ}

/-- A tube about a circle, between the distances `σ` and `ρ` from the axis, with coordinates of the
period `ℓ` whose frame is the multiple `c` of a gauge. -/
structure FlatTube (T : MetricFrame I M 4) (ℓ c σ ρ : ℝ) where
  /-- The gauge. -/
  gauge : T.Index
  /-- The coordinates. -/
  map : ℝ × EuclideanSpace ℝ (Fin 3) → M
  contMDiffOn_map :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ map (tubeDomain σ ρ)
  map_mem {v : ℝ × EuclideanSpace ℝ (Fin 3)} : v ∈ tubeDomain σ ρ → map v ∈ T.source gauge
  map_eq_iff {v w : ℝ × EuclideanSpace ℝ (Fin 3)} : v ∈ tubeDomain σ ρ → w ∈ tubeDomain σ ρ →
    (map v = map w ↔ v.2 = w.2 ∧ ∃ n : ℤ, w.1 = v.1 + n * ℓ)
  mfderiv_map {v : ℝ × EuclideanSpace ℝ (Fin 3)} (i : Fin 4) : v ∈ tubeDomain σ ρ →
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I map v (tubeVec i) = c • T.gauge gauge i (map v)

variable [CompleteSpace E]

/-- A connection along a curve, in a gauge. -/
def QuaternionBundle.alongCurve {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)
    (k : T.Index) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (γ : ℝ → M) (s : ℝ) : ℍ[ℝ] :=
  ∑ i, T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) •
    (F.potential k i (γ s) + F.turn k (γ s) (A (γ s) i))

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ)

/-- The coordinates of a point. -/
def coord (x : M) : ℝ × EuclideanSpace ℝ (Fin 3) := Function.invFunOn U.map (tubeDomain σ ρ) x

/-- The holonomy of a connection around the circle through a point which is parallel to the axis. -/
def holonomy (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  PropertyP.transport (F.alongCurve U.gauge A fun s => U.map ((U.coord x).1 + s, (U.coord x).2)) ℓ

/-- The closed part of the tube between the distances `R / 2` and `R` from the axis. -/
def shell (R : ℝ) : Set M := U.map '' {v | R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R}

/-- The part of the tube up to the distance `r` from the axis. -/
def core (r : ℝ) : Set M := U.map '' {v | ‖v.2‖ ≤ r}

/-- **The term of the parallel circles**, with support in the shell of radius `R`. -/
def circleTerm (F : QuaternionBundle T) (R r : ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  F.values.ofGauge U.gauge (U.shell R) fun x => WithLp.toLp 2
    (Pi.single 1 (-(Δ (tubePotential R) (U.coord x).2) • rotationAxis r (U.holonomy F A x)))

end FlatTube

end FurtherProofs.InstantonKnot
