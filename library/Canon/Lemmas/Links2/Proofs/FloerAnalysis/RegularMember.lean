import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular

/-!
# Regular solutions of a joining of paths

A joining of two paths of almost complex structures is a family of such structures over the strip.
The proofs call a holomorphic strip of the family regular when the linearised equation in a chart
along it is onto `L^p`. Officially the family has transversally cut out moduli spaces when the
linearised equation at each of its holomorphic strips is onto, between sections that decay
exponentially.

## Main results

* `Published2.Links.FloerAnalysis.forall_isRegularMember_iff`: all solutions of a straight joining
  of paths of the data of a diagram are regular exactly when its moduli spaces are officially cut
  out transversally.
-/

open scoped Manifold ENNReal

open HeegaardFloer FloerAnalysis
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember discs)

namespace Published2.Links.FloerAnalysis

/-- Let `K` be a straight joining of paths of the analytic data of a pointed Heegaard diagram. All
its holomorphic strips, in all classes between all generators, are regular in the sense of the
proofs exactly when `K` officially has transversally cut out moduli spaces. -/
theorem forall_isRegularMember_iff {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K T) :
    (∀ (x y : D.Generator) (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
      ∀ u ∈ discs K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) ↔
      IsTransverseStripFamily (fun s t => K t s) (TR.lowerTorus D) (TR.upperTorus D) :=
  ⟨fun hreg => FloerTheory.ContinuationEdge.isTransverseStripFamily A hp hp' h hK hS
      fun x y φ u hu _ => hreg x y φ u hu,
    fun htr x y _ _ hu => FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily A hp
      hp' h hK hS htr x y hu⟩

end Published2.Links.FloerAnalysis
