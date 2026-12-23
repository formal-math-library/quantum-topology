/-
Sets of holomorphic discs that are cut out by conditions on a mean.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Sign

/-!
# Discs cut out by conditions

Functions on the holomorphic discs of a class that near each disc are means cut out a set of discs.
If there is one condition less than the index, the set is a one-manifold, and the functions that
together with the conditions have the sign one are its positive coordinates.

## Main definitions

* `SeidelSmith.MeanCondition.IsGermAt`: near a disc a function is a mean.
* `SeidelSmith.IsCutOut`: a set of discs is cut out by conditions.
* `SeidelSmith.positiveCoordinates`: the positive coordinates.
-/

open Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Near the disc `w` of `M` the function `G` is the mean of `h`. -/
def MeanCondition.IsGermAt (h : MeanCondition d X k) (M : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (w : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Prop :=
  h.IsDefinedAt (stripForm w) ∧ ∀ᶠ u in 𝓝[M] w, G u = h.value (stripForm u)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The `k` conditions `G` cut out the set `S` of discs of the class `φ`: near each disc of `S` they
are a mean and `S` is a level of them. -/
structure IsCutOut (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : X} (φ : WhitneyClass Tα Tβ x y)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ)
    (S : Set C(Metric.closedBall (0 : ℂ) 1, X)) : Prop where
  subset : S ⊆ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ
  eventually_mem_iff : ∀ w ∈ S, ∀ᶠ u in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ] w,
    u ∈ S ↔ G u = G w
  exists_isGermAt : ∀ w ∈ S, ∃ h : MeanCondition d X k,
    h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) G w

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}

/-- The coordinates of a set `S` of discs cut out by the conditions `G` that are positive on their
domain: near each disc they are a mean, and the derivatives of the conditions and of this mean have
the sign one. -/
def positiveCoordinates (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ)
    (S : Set C(Metric.closedBall (0 : ℂ) 1, X)) : Set (Set S × (S → ℝ)) :=
  {f | IsOpen f.1 ∧ ContinuousOn f.2 f.1 ∧ InjOn f.2 f.1 ∧ ∀ w ∈ f.1,
    ∃ (h : MeanCondition d X k) (g : MeanCondition d X 1),
      h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G w ∧
      g.IsDefinedAt (stripForm w.1) ∧ (∀ᶠ u in 𝓝 w, f.2 u = g.value (stripForm u.1) 0) ∧
      HasFieldSign o J φ w.1 (fun v =>
        Fin.append (h.slope (stripForm w.1) v) (g.slope (stripForm w.1) v)) 1}

end SeidelSmith
