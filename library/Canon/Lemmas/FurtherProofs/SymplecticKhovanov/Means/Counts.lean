/-
The signed number of isolated discs that are cut out by conditions.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.BlockMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members

/-!
# Counting discs with conditions

A disc that is cut out by as many conditions as its index is isolated, and a coherent system of
orientations gives it a sign, that of the derivative of the conditions.  The signed numbers of these
discs are the entries of an endomorphism of the complex of two subsets.

## Main definitions

* `SeidelSmith.HasCutSign o J φ G u ε`, `SeidelSmith.cutSign`: the sign of an isolated disc.
* `SeidelSmith.cutCount`, `SeidelSmith.cutMap`: the signed numbers and the endomorphism.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The disc `u`, which the conditions `G` isolate, has the sign `ε`: near it `G` is a mean, and the
derivative of this mean has the sign `ε`. -/
def HasCutSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (ε : ℤ) : Prop :=
  ∃ h : MeanCondition d X k, h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
    HasFieldSign o J φ u (h.slope (stripForm u)) ε

open Classical in
/-- The sign of a disc that the conditions `G` isolate; zero if it has none. -/
def cutSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    ℤ :=
  if HasCutSign o J φ G u 1 then 1 else if HasCutSign o J φ G u (-1) then -1 else 0

/-- The signed number of the holomorphic discs from `x` to `y` in the set `S`, which are isolated by
the conditions `G`. -/
def cutCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    ∑ᶠ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, cutSign o J φ G u

/-- A common point `y` goes to the sum of the common points `x` weighted by the signed number of
discs from `x` to `y` in the set `S`. -/
def cutMap (R : Type*) [CommRing R] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ)
    (S : Set C(Metric.closedBall (0 : ℂ) 1, X)) : (↥(Tα ∩ Tβ) →₀ R) →ₗ[R] (↥(Tα ∩ Tβ) →₀ R) :=
  countMap fun x y => (cutCount o J G S x y : R)

end SeidelSmith
