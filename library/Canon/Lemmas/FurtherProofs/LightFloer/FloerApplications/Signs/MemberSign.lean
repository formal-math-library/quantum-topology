/-
Lemmas of `MemberSign`, with lighter imports.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.FloerAnalysis.Naturality.StripTransversality
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The sign of a member of a joining

The lemmas of `FloerApplications.Signs.MemberSign` that the proofs of the Floer groups use.

## Main results

* `FarFloer.Signs.IsMemberRep'`
-/

open scoped Manifold ContDiff Topology

open Set Filter HeegaardFloer SingularInstanton

open FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {T c : ℝ}

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {a b : ↥(Tα ∩ Tβ)}

variable {u : C(Metric.closedBall (0 : ℂ) 1, X)} {τ : ℝ}

/-- The representative `r` linearises the joining along the member `u` seen at the time `τ`. -/
structure IsMemberRep' (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : X}
    (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (τ : ℝ)
    (r : StripRep d X) : Prop where
  /-- The representative lies over the class. -/
  isOver : r.IsOver φ
  /-- Its map is the member, moved back by the time. -/
  map_eq : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u (p.1, p.2 + τ)
  /-- Its operator is the linearised equation of the joining moved back by the time. -/
  linearization : IsFamilyLinearization r fun s t => K (t + τ) s

end FarFloer.Signs

end
