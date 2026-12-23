/-
Lemmas only: thin triples whose middle generator is a signed cycle of highest degree.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TriangleMatching

/-!
# Signed triples

A signed triple is a thin triple of families with one basepoint whose last two families consist of
combinations of each other in homology, and whose middle generator is of highest degree and a signed
cycle at good paths near the complex structure.  Small fingers and thin slides make such triples.

## Main definitions

* `FurtherProofs.ContactClass.IsSignedTriple`: signed triples.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerTheory FloerTheory.Differences
open FloerTheory.TriangleLevels (signedDiscs)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3}

/-- **Signed triples.**  Triangles through one generator of the last two families, which has the
highest degree and is a signed cycle, match the generators `S` and `S'`. -/
structure IsSignedTriple (Δ : MultiAnalyticData D) (m : Fin D.k) (S : Set (D.Generator 0 1))
    (S' : Set (D.Generator 0 2)) (Q : Set D.Surface) : Prop where
  /-- The last family consists of combinations of the middle one. -/
  span : ∀ i, ∃ n : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
    Circle.degree (u.comp ⟨D.curve 2 i, (D.curve_isSmoothEmbedding 2 i).isEmbedding.continuous⟩) =
      ∑ k, n k * Circle.degree
        (u.comp ⟨D.curve 1 k, (D.curve_isSmoothEmbedding 1 k).isEmbedding.continuous⟩)
  /-- The middle family consists of combinations of the last one. -/
  span_symm : ∀ i, ∃ n : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
    Circle.degree (u.comp ⟨D.curve 1 i, (D.curve_isSmoothEmbedding 1 i).isEmbedding.continuous⟩) =
      ∑ k, n k * Circle.degree
        (u.comp ⟨D.curve 2 k, (D.curve_isSmoothEmbedding 2 k).isEmbedding.continuous⟩)
  /-- The matching by the triangles through one generator, which is a signed cycle of highest
  degree. -/
  exists_corner : ∃ (θ : D.Generator 1 2) (E : Type) (_ : Finite E) (e : S ⊕ (E ⊕ E) ≃ S'),
    IsThinTriple Δ m θ e Q ∧
    (∀ y : D.Generator 1 2, ∃ (φ : WhitneyClass (torus (range ∘ D.curve 1))
        (torus (range ∘ D.curve 2)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.curve 1) (range ∘ D.curve 2) φ μ ∧
        IsWFree (range ∘ D.curve 1) (range ∘ D.curve 2) D.w φ ∧ 0 ≤ μ) ∧
    ∃ obc : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
        (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)),
      ∀ Good : D.PathOn → Prop, (Δ.pairData 1 2 (by decide)).HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
        ∃ P ∈ O, Δ.IsGoodPath 3 1 2 (by decide) P ∧ Good P ∧
          ∀ (y : D.Generator 1 2) (k : ℤ), signedDiscs obc P (D.w m) θ y k = 0

end FurtherProofs.ContactClass

end
