/-
Paths of monopole fields in any gauge, as functions on the cylinder, and uniform perturbations.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize

/-!
# Monopole trajectories on slabs

A trajectory on `I × Y` which is moved by a gauge transformation that depends on the time gets a
connection with a time component `c`.  The pair of `c` and the path of fields `w` is a function on
the cylinder, for which the flow equation with the Coulomb condition is an elliptic system.

For limits of trajectories the perturbation may depend on the time and on the number of the
trajectory, as long as the estimates of tame perturbations hold for all of them at once.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsFlowOn he u p I z`: `z` is a trajectory at the times in `I`.
* `FurtherProofs.MonopoleKnot.slabField c w`: the function on the cylinder.
* `FurtherProofs.MonopoleKnot.turnPath he u θ g z`, `FurtherProofs.MonopoleKnot.phaseTime θ`:
  the path `z` moved by `exp (i θ / 2) g`, and the time component which arises.
* `FurtherProofs.MonopoleKnot.gaugeVelocity he u c w t`: the velocity of the path for the
  connection.
* `FurtherProofs.MonopoleKnot.slabDivergence he c w`: zero in Coulomb gauge.
* `FurtherProofs.MonopoleKnot.IsTameFamily he u m p`: perturbations that are tame all at once, up
  to the order `m`.
* `FurtherProofs.MonopoleKnot.TendsToPath e J z w`: convergence with all derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The path of fields `w` with the time component `c` as a function on the cylinder. -/
def slabField {Y : Type*} (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : PairSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (c p.1 p.2) ((w p.1).1 p.2)), (w p.1).2 p.2)

/-- The gauge transformation `exp (i θ / 2) g` at the time `t`. -/
def phaseTurn {Y : Type*} (θ : ℝ → Y → ℝ) (g : Y → ℂ) (t : ℝ) (y : Y) : ℂ :=
  Complex.exp ((θ t y / 2 : ℝ) * Complex.I) * g y

/-- The time component of the connection which is zero before it is moved by `exp (i θ / 2)`. -/
def phaseTime {Y : Type*} (θ : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ := -deriv (fun s => θ s y) t

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The path `z` is a trajectory of the gradient perturbed by `p` at the times in `I`. -/
def IsFlowOn (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (I : Set ℝ)
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsSmoothFamily z ∧ ∀ t ∈ I, timeDeriv 1 z t = -gradient he u (p t) (z t)

/-- The path `z` moved by the gauge transformation `exp (i θ / 2) g`. -/
def turnPath (θ : ℝ → Y → ℝ) (g : Y → ℂ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) :
    MonopoleFloer.Field Y :=
  gaugeField he u (phaseTurn θ g t) (z t)

/-- The velocity of the path `w` for the connection with time component `c`. -/
def gaugeVelocity (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y) (t : ℝ) :
    MonopoleFloer.Field Y :=
  timeDeriv 1 w t + orbitDirection he u (w t) fun y => c t y / 2

/-- The divergence on the cylinder of the one-form of the path `w` with the time component `c`. -/
def slabDivergence (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : ℝ :=
  ∑ i, (frameDeriv (cylinderFrame e) i (fun x => (slabField c w x).fst i) p +
    frameDivergence (isLocalFrameOn_cylinderFrame he) i p * (slabField c w p).fst i)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The perturbations `p n t`, applied at the time `t` to the `n`-th path, have the properties of
one tame perturbation up to the order `m`, with bounds that do not depend on `n` and `t`. -/
structure IsTameFamily (m : ℕ∞) (p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) :
    Prop where
  /-- Smooth paths go to smooth paths. -/
  smooth : ∀ n z, IsSmoothFamily z → IsSmoothFamily fun t => p n t (z t)
  /-- The perturbations are equivariant for gauge transformations. -/
  apply_gaugeField : ∀ n t, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
    p n t (gaugeField he u g x) = turnField he u g (p n t x)
  /-- The values grow at most linearly in the spinor. -/
  linear_bound : ∃ B : ℝ, ∀ n t x, IsSmoothField x →
    fieldNorm e 0 (p n t x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)
  /-- Over pieces of length one the covariant `L²_1` norm of the values is bounded by the `L²_1`
  norm of the argument. -/
  covariant_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ (n : ℕ) (s : ℝ) (c : ℝ → Y → ℝ)
    (z : ℝ → MonopoleFloer.Field Y),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
    covariantNormSq he u 0 0 z + functionNormSq e c ≤ R →
    covariantNormSq he u c (fun t => (z t).1) (fun t => p n (t + s) (z t)) ≤ C
  /-- Over pieces of length one Cauchy sequences go to Cauchy sequences, in every order from one
  to `m`, also for a subsequence of the perturbations. -/
  cauchy : ∀ (j : ℕ) (s : ℝ) (l : ℕ → ℕ) (z : ℕ → ℝ → MonopoleFloer.Field Y), 1 ≤ j → j ≤ m →
    Tendsto l atTop atTop → (∀ n, IsSmoothFamily (z n)) →
    Tendsto (fun i : ℕ × ℕ => pathNormNat e j (z i.1 - z i.2)) atTop (nhds 0) →
    Tendsto (fun i : ℕ × ℕ => pathNormNat e j ((fun t => p (l i.1) (t + s) (z i.1 t)) -
      fun t => p (l i.2) (t + s) (z i.2 t))) atTop (nhds 0)

variable (e) in
/-- The paths `z n` tend to the path `w` over the times in `J`, with all derivatives. -/
def TendsToPath (J : Set ℝ) (z : ℕ → ℝ → MonopoleFloer.Field Y) (w : ℝ → MonopoleFloer.Field Y) :
    Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ k, Tendsto (fun n => sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) k
    (slabField 0 (z n) - slabField 0 w)) atTop (nhds 0)

end FurtherProofs.MonopoleKnot
