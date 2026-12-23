/-
Four-manifolds joined along a thin tube about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Rigid

/-!
# Sums along a circle

Let `K` be a knot in a closed three-manifold `Y`.  The cylinder over `Y` without a neighbourhood of
`K` at the time zero is joined to a closed four-manifold `L` without a tube about a circle.  The
result has the same ends as the cylinder.  If the tube is thin, then a solution of small energy on
the sum is a constant connection on the one side and a given connection on the other side.

## Main definitions

* `FurtherProofs.InstantonKnot.CircleSum Y L M u ℓ`: the manifold `M` as such a sum.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit`: bundles, metrics and terms of the equation on
  the sum and on its two sides which agree.
* `FurtherProofs.InstantonKnot.CircleSum.IsJoined`: connections which are joined from given ones.
* `FurtherProofs.InstantonKnot.FlatTube.IsDetermined`: the only solution off a tube.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist`: parallel sections commute.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.energy`: the energy up to a time.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The points of the product with the line which are near the core of the tube `τ` at the time
zero. -/
def tubeBox {Y : Type*} (τ : Circle × ℂ → Y) (b : ℝ) : Set (ℝ × Y) :=
  {q | |q.1| ≤ b ∧ ∃ p : Circle × ℂ, ‖p.2‖ ≤ b ∧ τ p = q.2}

/-- The manifold `M` has two sides which overlap: the cylinder over `Y` without a neighbourhood of
the core of a tube at the time zero, and `L` without a neighbourhood of the axis of the tube with
the coordinates `u`, which have the period `ℓ`. -/
structure CircleSum (Y : Type) (L M : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace L] [TopologicalSpace M]
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → L) (ℓ : ℝ) where
  /-- The tube in the three-manifold. -/
  tube : Circle × ℂ → Y
  isTube : IsTube tube
  /-- The side of the cylinder. -/
  outer : OpenPartialHomeomorph (ℝ × Y) M
  /-- The side of the closed four-manifold. -/
  inner : OpenPartialHomeomorph L M
  /-- The sizes of three neighbourhoods of the core in the cylinder. -/
  size : Fin 3 → ℝ
  strictMono_size : StrictMono size
  size_pos : 0 < size 0
  /-- The radii of three tubes in the closed four-manifold. -/
  radius : Fin 3 → ℝ
  strictMono_radius : StrictMono radius
  radius_pos : 0 < radius 0
  source_outer : outer.source = (tubeBox tube (size 0))ᶜ
  source_inner : inner.source = (u '' {v | ‖v.2‖ ≤ radius 0})ᶜ
  exists_eq (x : M) : (∃ q ∉ tubeBox tube (size 1), outer q = x) ∨
    ∃ p ∉ u '' {v | ‖v.2‖ ≤ radius 1}, inner p = x
  outer_notMem {q : ℝ × Y} : q ∉ tubeBox tube (size 2) → outer q ∉ inner.target
  inner_notMem {p : L} : p ∉ u '' {v | ‖v.2‖ ≤ radius 2} → inner p ∉ outer.target
  exists_tube_eq {v : ℝ × EuclideanSpace ℝ (Fin 3)} : radius 0 < ‖v.2‖ → ‖v.2‖ ≤ radius 1 →
    ∃ w : ℂ, (outer.symm (inner (u v))).2 = tube (Circle.exp (2 * Real.pi / ℓ * v.1), w)

section Determined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Parallel sections over `s` commute.  For a flat connection in a solid torus this says that its
holonomy along the core is neither `1` nor `-1`. -/
def QuaternionBundle.HasTwist {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) (s : Set M)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ f g : M → ℍ[ℝ],
    (∀ x ∈ s, F.IsSmoothAt f x ∧ ∀ i, F.deriv i f x + A x i * f x - f x * A x i = 0) →
    (∀ x ∈ s, F.IsSmoothAt g x ∧ ∀ i, F.deriv i g x + A x i * g x - g x * A x i = 0) →
      ∀ x ∈ s, f x * g x = g x * f x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- A solution of the equation with the term `τ` off the tube of radius `r` has no charge in this
tube, unless the charge is negative, it is flat up to the distance `r₀` from the axis, and farther
out it is the connection `B`, up to gauge transformations. -/
def FlatTube.IsDetermined {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T)
    (τ : (M → FormSpace) → M → FormSpace) (B : M → FormSpace) (r₀ r : ℝ) : Prop :=
  ∀ A, F.IsConnection A →
    (∀ x ∉ U.core r, ∀ i : Fin 3, F.selfDualCurvature A i x + τ A x i.succ = 0) →
      0 ≤ ∫ x in U.core r, F.chargeDensity A x ∂T.volume →
        ∫ x in U.core r, F.chargeDensity A x ∂T.volume = 0 ∧
        (∀ x ∈ U.core r₀, x ∉ U.core r → ∀ i j, F.curvature A i j x = 0) ∧
        ∃ u ∈ F.gaugeGroup, ∀ x ∉ U.core (16 * r), F.gaugeTransform u A x = B x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The energy of a connection up to the time `R`: the charge and the change of the perturbations of
the Chern-Simons functions.  For solutions it does not decrease with `R`, as soon as the equation is
that of the slices. -/
def QuaternionBundle.Ends.energy (W : F.Ends N ε) (A : M → FormSpace) (R : ℝ) : ℝ :=
  (∫ x in {x | W.time x ≤ R}, F.chargeDensity A x ∂T.volume) -
    ∑ k, ε k * (N k).term.function ((W.toEnd k).slice A (ε k * R))

end Determined

namespace CircleSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {N : SliceDatum (𝓡 3)} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}

/-- The bundle `F`, the metric `G` and the term `Q` of the equation on the sum are those of the
cylinder on the one side and `F'` and `Q'` on the other side.  Between the sides there is no term.
The ends are those of the cylinder, and the perturbation of the slices acts off the tube. -/
structure IsSplit (S : CircleSum N.Slice L M u ℓ)
    (W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N) (G : T.Stretch)
    (Q : (M → FormSpace) → M → FormSpace) (F' : QuaternionBundle T')
    (Q' : (L → FormSpace) → L → FormSpace) : Prop where
  isIdentification_outer :
    N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer
  isIdentification_inner : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle S.inner
  metric_eq_one {q : ℝ × N.Slice} : q ∉ tubeBox S.tube (S.size 2) → G.toFun (S.outer q) = 1
  exists_endAt_eq : ∃ a > S.size 2,
    (∀ t < 0, ∀ y, (W.endAt (.inl 0)).map (t, y) = S.outer (t - a, y)) ∧
    ∀ t > 0, ∀ y, (W.endAt (.inr 0)).map (t, y) = S.outer (t + a, y)
  term_outer {A : M → FormSpace} {B : ℝ × N.Slice → FormSpace} {q : ℝ × N.Slice} :
    F.IsConnection A → N.bundle.cylinder.IsConnection B →
      (∀ q ∉ tubeBox S.tube (S.size 2), A (S.outer q) = B q) → q ∉ tubeBox S.tube (S.size 2) →
        Q A (S.outer q) = liftForm (N.term.toFun (timeSlice B q.1) q.2)
  term_inner {A : M → FormSpace} {B : L → FormSpace} {p : L} : F.IsConnection A →
    F'.IsConnection B → (∀ p ∉ u '' {v | ‖v.2‖ ≤ S.radius 2}, G.components A (S.inner p) = B p) →
      p ∈ S.inner.source → Q A (S.inner p) = Q' B p
  term_eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A →
    (∀ q ∉ tubeBox S.tube (S.size 2), S.outer q ≠ x) → x ∉ S.inner.target → Q A x = 0
  sliceTerm_eq_zero {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : Circle × ℂ} :
    N.bundle.IsConnection B → ‖p.2‖ ≤ S.size 2 → N.term.toFun B (S.tube p) = 0
  majorant_congr {f g : N.Slice → ℝ≥0∞} :
    (∀ y, (∀ p, ‖p.2‖ ≤ S.size 2 → S.tube p ≠ y) → f y = g y) →
      N.term.majorant.toFun f = N.term.majorant.toFun g

/-- The constant connection on the side of the cylinder. -/
def constant (S : CircleSum N.Slice L M u ℓ) (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : M) :
    FormSpace := liftForm (B (S.outer.symm x).2)

/-- The part of the side of the cylinder which is left if the other side is taken away off the open
tube of the second radius. -/
def outerPart (S : CircleSum N.Slice L M u ℓ) : Set (ℝ × N.Slice) :=
  {q | q ∈ S.outer.source ∧
    ∀ p ∈ S.inner.source, S.inner p = S.outer q → p ∈ u '' {v | ‖v.2‖ < S.radius 1}}

/-- The connection `A` on the sum is the constant connection `B` on the side of the cylinder and the
connection `B'` off the tube of radius `r` on the other side, up to gauge transformations. -/
structure IsJoined (S : CircleSum N.Slice L M u ℓ) (G : T.Stretch) (F' : QuaternionBundle T')
    (A : M → FormSpace) (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (B' : L → FormSpace) (r : ℝ) :
    Prop where
  outer : N.bundle.cylinder.IsGaugeEquivalentOn S.outerPart (A ∘ S.outer) fun q => liftForm (B q.2)
  inner : F'.IsGaugeEquivalentOn (u '' {v | ‖v.2‖ ≤ r})ᶜ (G.components A ∘ S.inner) B'

end CircleSum

end FurtherProofs.InstantonKnot
