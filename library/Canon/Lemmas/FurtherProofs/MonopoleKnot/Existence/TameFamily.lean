/-
Families of tame perturbations and regular flow lines.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow

/-!
# Families of tame perturbations

The tame perturbations of the Chern-Simons-Dirac functional that serve to make its flow lines
regular depend linearly and continuously on a parameter in a Banach space.  They vanish to second
order at the critical points and separate the points and the velocities of paths elsewhere.

A flow line is regular if the linearised equation along it is solvable.  The obstruction are the
decaying solutions of the adjoint equation, and a family detects them along a flow line if none of
them is orthogonal to all perturbations.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsRegularLine he u q x y z`: the regular flow lines.
* `FurtherProofs.MonopoleKnot.IsObstruction he u q z k`: the decaying solutions of the adjoint
  equation.
* `FurtherProofs.MonopoleKnot.TameFamily he u E`: families of tame perturbations.
* `FurtherProofs.MonopoleKnot.TameFamily.VanishesOn`,
  `FurtherProofs.MonopoleKnot.TameFamily.Separates`,
  `FurtherProofs.MonopoleKnot.TameFamily.Detects`: their behaviour at the critical points, along
  paths and along flow lines.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The flow line `z` from `x` to `y` is *regular*: the linearised equation is solvable for every
right side with compact support in time. -/
def IsRegularLine (x y : MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∀ k : ℝ → MonopoleFloer.Field Y, IsSmoothFamily k → (∃ R : ℝ, ∀ t, R ≤ |t| → k t = 0) →
    ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = k

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The path `k` of variations along `z` is an *obstruction*: a solution of the adjoint of the
linearised equation which decays exponentially and is orthogonal to the gauge orbits. -/
structure IsObstruction (z k : ℝ → MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothFamily k
  exists_fieldNorm_le : ∃ C δ : ℝ, 0 < δ ∧ ∀ t, fieldNorm e 0 (k t) ≤ C * Real.exp (-δ * |t|)
  flow : ∀ t, timeDeriv 1 k t = fieldDerivative (gradient he u q) ![k t] (z t)
  fieldInner_eq_zero : ∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
    fieldInner e (k t) (orbitDirection he u (z t) f) = 0

variable [CompactSpace Y] [T2Space Y]

/-- Tame perturbations which depend linearly and continuously on a parameter in a normed space. -/
structure TameFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The perturbation for each parameter. -/
  map : E →ₗ[ℝ] MonopoleFloer.Field Y → MonopoleFloer.Field Y
  isTame : ∀ ε, IsTame he u (map ε)
  exists_pathNormNat_le : ∀ (k : ℕ) (z : ℝ → MonopoleFloer.Field Y), IsSmoothFamily z →
    ∃ C : ℝ, ∀ ε, pathNormNat e k (fun t => map ε (z t)) ≤ C * ‖ε‖

namespace TameFamily

variable {he u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : TameFamily he u E)

/-- The perturbations *vanish to second order* at the pairs of `C`. -/
def VanishesOn (C : Set (MonopoleFloer.Field Y)) : Prop :=
  ∀ x ∈ C, ∀ ε, Q.map ε x = 0 ∧
    ∀ h, IsSmoothField h → fieldDerivative (Q.map ε) ![h] x = 0

/-- The perturbations *separate* off `C`.  Let `z` be a path between pairs of `C` which does not
meet `C` and does not come back to a gauge class.  Then a path of variations along `z` which is
orthogonal to all perturbations is tangent to `z` modulo gauge. -/
def Separates (C : Set (MonopoleFloer.Field Y)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z w : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → IsSmoothFamily w →
    TendsToField e atBot z x → TendsToField e atTop z y → (∀ t, (z t).2 ≠ 0 ∧ z t ∉ C) →
    (∀ s t, ∀ g ∈ gaugeGroup Y, z s = gaugeField he u g (z t) → s = t) →
    (∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → timeDeriv 1 z t ≠ orbitDirection he u (z t) f) →
    Integrable (fun t => fieldNorm e 0 (w t)) →
    (∀ ε, ∫ t, fieldInner e (Q.map ε (z t)) (w t) = 0) →
    ∀ t, ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      w t = r • timeDeriv 1 z t + orbitDirection he u (z t) f

/-- The perturbations *detect* the obstructions along `z`: none of them is orthogonal to all
perturbations. -/
def Detects (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∀ k, IsObstruction he u q z k → (∀ ε, ∫ t, fieldInner e (Q.map ε (z t)) (k t) = 0) → k = 0

end TameFamily

end FurtherProofs.MonopoleKnot
