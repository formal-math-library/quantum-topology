/-
Diagrams of a manifold and of a surgered one on a common surface.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube

/-!
# Diagrams of a surgery on a common surface

A diagram of the manifold of a knot and one of the surgered manifold lie on a common surface, which
is off the tube of the knot.  The discs of their circles tell which of them is dual to the knot.
This is what a turned two-handle triple holds before the knot is known to be a core dual to one of
its circles.

## Main definitions

* `FurtherProofs.ContactClass.DualCore.PlacedPair`: the two diagrams on a common surface.
* `FurtherProofs.ContactClass.DualCore.Placed.IsCoreSystem`: numbered circles with their discs.
-/

open scoped Manifold ContDiff
open Set Metric Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The diagrams `D₀` of the surgered manifold and `D` of the manifold of the knot lie on a common
surface off the tube `T` of the knot. -/
structure PlacedPair {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    (T : Knot.Tube K) (D₀ : AnalyticDiagram (-X₀.orientation))
    (D : AnalyticDiagram (-X.orientation)) where
  /-- The two surfaces are one. -/
  surface : D₀.Surface ≃ₜ D.Surface
  /-- The tube is in the upper body. -/
  tube_subset : T.closedTube ⊆ D.upperBody \ D.lowerBody
  /-- Off the knot the manifolds are identified, with the surfaces and the bodies. -/
  exists_dualTube : ∃ E : DualTube X X₀ T,
    (∀ x, E.toBase (D₀.inclusion x) = D.inclusion (surface x)) ∧
      (∀ y, y ∈ D₀.lowerBody ↔ E.toBase y ∈ D.lowerBody) ∧
      ∀ y, y ∈ D₀.upperBody ↔ E.toBase y ∈ D.upperBody

namespace Placed

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {D : AnalyticDiagram (-X.orientation)}

/-- The common surface in the manifold of the knot. -/
def surfaceMap (σ : PlacedPair T D₀ D) : D₀.Surface → X.carrier :=
  D.inclusion ∘ σ.surface

/-- The surgered manifold with its diagram, identified with that of the knot off the cores. -/
theorem exists_dualTube (σ : PlacedPair T D₀ D) :
    ∃ E : DualTube X X₀ T, (∀ x, E.toBase (D₀.inclusion x) = surfaceMap σ x) ∧
      (∀ y, y ∈ D₀.lowerBody ↔ E.toBase y ∈ D.lowerBody) ∧
      ∀ y, y ∈ D₀.upperBody ↔ E.toBase y ∈ D.upperBody :=
  σ.exists_dualTube

/-- The circles `b` and `g` on the common surface are the upper circles of `D` and of `D₀`, numbered
so that `b 0` bounds a disc with one point on the knot and the others bound discs off the knot,
`b 0` and `g 0` cross at the parameter `1` and nowhere else, and `b i` is off `g k` for `k ≠ i`. -/
structure IsCoreSystem (σ : PlacedPair T D₀ D) {n : ℕ}
    (b g : Fin (n + 1) → C(Circle, D₀.Surface)) : Prop where
  range_fst : ∃ r : Fin (n + 1) ≃ Fin (D.genus + 1 - 1), ∀ i,
    range (surfaceMap σ ∘ b i) = range (D.inclusion ∘ D.upper (r i))
  range_snd : ∃ r : Fin (n + 1) ≃ Fin (D₀.genus + 1 - 1), ∀ i, range (g i) = range (D₀.upper (r i))
  smooth : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i) ∧
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)
  disjoint : ∀ i k, i ≠ k → Disjoint (range (b i)) (range (b k)) ∧
    Disjoint (range (g i)) (range (g k)) ∧ Disjoint (range (b i)) (range (g k))
  connected : IsPreconnected (⋃ i, range (b i))ᶜ ∧ IsPreconnected (⋃ i, range (g i))ᶜ
  apply_eq_iff : ∀ s t, b 0 s = g 0 t ↔ s = 1 ∧ t = 1
  crossing : crossingSign (b 0) (g 0) 1 1 ≠ 0
  exists_disc : ∃ F : closedBall (0 : ℂ) 1 → X.carrier, IsEmbedding F ∧ range F ⊆ D.upperBody ∧
    (∀ z, F z ∈ range (K 0) ↔ (z : ℂ) = 0) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b 0 u)
  exists_disc_off : ∀ i : Fin n, ∃ F : closedBall (0 : ℂ) 1 → X.carrier, Continuous F ∧
    range F ⊆ D.upperBody \ range (K 0) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b i.succ u)

end Placed

end FurtherProofs.ContactClass.DualCore

end
