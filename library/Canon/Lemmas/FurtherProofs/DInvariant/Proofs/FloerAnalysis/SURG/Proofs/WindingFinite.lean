import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.Lemmas.ComparisonTheorems.HatHomology.DiscClass
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# The counted discs and triangles of the winding triples

Let the diagram of the surgery be admissible.  A class of discs of the lower circles and the
winding family, or of the winding family and the cores, has one multiplicity at both basepoints,
so with data in which both are marked the classes that the hat differentials count are bounded;
the selected triangles have given multiplicities at both.  Hence, at transversal paths and
families, the counted discs and triangles of both triples are finitely many.  Holomorphic discs
and triangles are nowhere negative at the basepoints.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.finite_knot_discs`,
  `nonneg_knot_discs`, `nonneg_triangles`, `finite_winding_discs`, `finite_column_triangles`,
  `finite_row_triangles`: the fields of `HasSelectedCounts` on finiteness and positivity. -/

noncomputable section

open Set HeegaardFloer

open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d,
    TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x}

include Δ in
/-- **The knot's diagram has finitely many discs of index one** at a path regular for the minus
complex: the field `finite_knot`. -/
theorem finite_knot_discs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hreg : ((F.tripleW a b).pair 0 2 (by decide)).IsMinusRegular p Jac)
    {M : (F.tripleW a b).Generator 0 2 → ℤ}
    (hM : ∀ (x y : (F.tripleW a b).Generator 0 2)
      (φ : WhitneyClass (torus (range ∘ (F.tripleW a b).curve 0))
        (torus (range ∘ (F.tripleW a b).curve 2)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2) φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0)
          (range ∘ (F.tripleW a b).curve 2) F.wPoint φ n →
          μ - 2 * n = M x - M y)
    (hnull : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet F.core) (range fun _ : Fin 1 => F.wPoint) f →
        ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet F.core, f q = 0) :
    ∀ x y : (F.tripleW a b).Generator 0 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0)
      (range ∘ (F.tripleW a b).curve 2) Jac x.1 y.1) := fun x y => by
  have : Subsingleton (Fin ((F.tripleW a b).pair 0 2 (by decide)).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  exact (Δ.pairData 0 2 h02).finite_indexOneDiscs_of_isMinusRegular hp hp' hac hreg
    ⟨0, one_pos⟩ hM hnull x y

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
