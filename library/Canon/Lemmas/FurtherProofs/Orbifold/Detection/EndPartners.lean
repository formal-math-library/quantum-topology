/-
Times at which the solutions on the ends of a bordism come again.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.HiddenEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Meetings

/-!
# Times which come again on ends

Solutions on the ends of a bordism run against the gradient of the Chern-Simons function with a part
of the perturbation.  Let the gradients of the function and of the perturbation be independent at a
time.  Then only for countably many such times the gauge class comes again on some end at a time
with another part of the perturbation.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsEndLine.eq_of_gradient_eq_zero`: ends which do not move.
* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds.countable_partners`: times which come again.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {φ : ℝ → ℝ} {ε t t₀ : ℝ} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- An end whose gradient vanishes at one late time is constant at late times. -/
theorem SliceTerm.IsEndLine.eq_of_gradient_eq_zero (h : S.IsEndLine φ ε a b)
    (hφ : ∀ t, 1 ≤ t → φ t = 1) (hε : ε * ε = 1) (ht₀ : 1 ≤ ε * t₀) (h0 : S.gradient (a t₀) = 0)
    (ht : 1 ≤ ε * t) : a t = a t₀ := by
  have h1 : S.IsFlowLine {t | 1 ≤ ε * t} fun _ => a t₀ :=
    ⟨(h.isConnectionPath.isConnection t₀).path, fun t _ x => by
      rw [h0, Pi.zero_apply, neg_zero]
      exact hasDerivAt_const t _⟩
  exact (h.isFlowLine hφ).eqOn_of_eq (ordConnected_le_mul hε 1) h1 ht₀ rfl ht

end Line

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {S : SliceTerm F} {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
  {ε : κ → ℝ} {a w : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

namespace SliceTerm.IsHiddenOnEnds

variable (h : S.IsHiddenOnEnds e A₀ φ ε a w b Γ)
include h

/-- The times at which the two gradients are independent and the connection comes again on some end
with another factor are countable. -/
theorem countable_partners (hU : F.IsPart e A₀) (k : κ) :
    {t | 1 / 4 < ε k * t ∧ LinearIndependent ℝ ![S.gradient (a k t), S.toFun (a k t)] ∧
      ∃ l s, 1 / 4 < ε l * s ∧ φ (ε k * t) ≠ φ (ε l * s) ∧
        F.IsGaugeEquivalent (a k t) (a l s)}.Countable := by
  refine (countable_iUnion fun l => (hU.countable_meeting (S := S) (s := {t | 1 / 4 < ε k * t})
    (s' := {t | 1 / 4 < ε l * t}) (α := fun t => φ (ε k * t)) (γ := fun t => φ (ε l * t))
    (h.isEndLine k).isConnectionPath (h.isEndLine l).isConnectionPath
    (fun t ht x => (h.isEndLine k).velocity_eq t x ht)
    (fun t ht x => (h.isEndLine l).velocity_eq t x ht)
    (h.eq_zero_of_covForm k)).image Prod.fst).mono ?_
  rintro t ⟨ht, hi, l, s, hs, hne, hu⟩
  exact mem_iUnion.2 ⟨l, (t, s), ⟨ht, hs, hne, hi, hu⟩, rfl⟩

omit [T2Space X] [ConnectedSpace X] in
/-- The times at which the two gradients are independent are open. -/
theorem isOpen_independent (k : κ) :
    IsOpen {t | LinearIndependent ℝ ![S.gradient (a k t), S.toFun (a k t)]} :=
  (S.isConnectionPath_gradient (h.isEndLine k).isConnectionPath).isOpen_linearIndependent
    (S.isConnectionPath (h.isEndLine k).isConnectionPath)

end SliceTerm.IsHiddenOnEnds

end FurtherProofs.Orbifold
