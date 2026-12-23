import Canon.Lemmas.FloerAnalysis.BP.NoIndexZero
import Canon.Lemmas.FloerAnalysis.CLS.Domain

/-!
# The index formula in a diagram

The proofs use the property `FloerAnalysis.BP.HasIndexFormula` of a pointed diagram.  It is the
conclusion of the index formula of the library,
`FloerAnalysis.existsUnique_isMaslovIndex_and_index_formula`, for all classes of the diagram.

## Main result

* `hasIndexFormula_iff`: the property is that conclusion.
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.FloerAnalysis

/-- **The property is the index formula.**  It says that every class of discs between two generators
has exactly one Maslov index and has a domain, and that this index is the sum of the Euler measure
and the two point measures of each domain of the class. -/
theorem hasIndexFormula_iff (D : PointedDiagram) : BP.HasIndexFormula D ↔
    ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        (∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) ∧
        ∀ (μ : ℤ) (f : D.Surface → ℤ),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 :=
  ⟨fun h x y φ => ⟨(h x y φ).1, exists_isDomain φ, (h x y φ).2⟩,
    fun h x y φ => ⟨(h x y φ).1, (h x y φ).2.2⟩⟩

end Published2.Links.FloerAnalysis
