/-
The grid τ-invariant is the τ-invariant, from the analytic inputs.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan

/-!
# The agreement of the two τ-invariants

Every grid presentation of a knot has a grid τ-invariant, and it is the only value of `τ` of the
knot (Manolescu, Ozsváth and Sarkar, Corollary 3.4).  The analytic theorems that this rests on
are hypotheses: the counts in nice diagrams, the effect of extra pairs of basepoints and
independence of the analytic data.  The index formula, the classes joining the generators,
admissibility, the existence of a diagram with data and the square of the minus differential up to
a multiple of `U` are proved.

## Main results

* `FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf`: the classes joining generators.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis

/-- On a diagram of the three-sphere two generators are joined by a class with one multiplicity
at all basepoints. -/
theorem exists_class_multiplicity_of_isDiagramOf {D : PointedDiagram}
    (h : D.IsDiagramOf (Manifold.sphereOrientation 3 :
      Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, f, c, hf, hc⟩ :=
    PointedDiagram.exists_isDomain_of_span (PointedDiagram.IsDiagramOf.degree_eq_sum h) x y
  exact ⟨φ, c, fun i => (hf (D.w i) (D.w_notMem i) c).2 (hc i).symm⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
