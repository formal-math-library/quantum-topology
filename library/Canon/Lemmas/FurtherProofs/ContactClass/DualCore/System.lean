/-
The circles of a turned two-handle triple on the common surface.
-/
import Canon.FloerAnalysis.TurnedTwoHandle

/-!
# The circles of a turned two-handle triple

The upper circles of the two diagrams of a turned two-handle triple lie on one surface.  They are
numbered here so that the first circles are the one dual to the knot and the framing circle.

## Main definitions

* `FurtherProofs.ContactClass.DualCore.surfaceMap`: the surface in the manifold of the knot.
* `FurtherProofs.ContactClass.DualCore.IsCoreSystem`: the numbered circles with their discs.
-/

open scoped Manifold ContDiff
open Set Metric Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The common surface of a turned two-handle triple in the manifold of the knot. -/
def surfaceMap (σ : TurnedTwoHandleTriple h D₀ J₀ D J) : D₀.Surface → X.carrier :=
  D.inclusion ∘ σ.surfaceEquiv.1

/-- The circles `b` and `g` on the common surface are the upper circles of `D` and of `D₀`, numbered
so that `b 0` bounds a disc with one point on the knot and the others bound discs off the knot,
`b 0` and `g 0` cross at the parameter `1` and nowhere else, and `b i` is off `g k` for `k ≠ i`. -/
structure IsCoreSystem (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {n : ℕ}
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

end FurtherProofs.ContactClass.DualCore

end
