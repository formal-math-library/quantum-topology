/-
Classes of a diagram of a knot in the three-sphere with one pair of basepoints.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan

/-!
# Classes of a knot diagram with one basepoint

In the three-sphere the circles span the loops of the surface, so two generators of a diagram of
a knot with one pair of basepoints are joined by a class; and the diagram has no periodic domain,
so a class is determined in domain and index by its multiplicity at the basepoint.

## Main results

* `FloerAnalysis.PointedDiagram.exists_class_of_isKnotDiagramOf`: the classes, with their index.
-/

open Set Metric HeegaardFloer Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis _root_.FloerAnalysis.PointedDiagram

variable {D : PointedDiagram} {z : Fin D.k → D.Surface}

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Two generators are joined by a class with a Maslov index and one multiplicity at the basepoint,
zero when each family has two circles or more.  With one circle in each family a torus has one
class between two generators and its multiplicity can be non-zero. -/
theorem exists_class_of_isKnotDiagramOf (h : D.IsKnotDiagramOf o z K) (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (c μ : ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘
          D.upper) φ f ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ (∀ m, f (D.w m) = c) ∧
        (2 ≤ D.d → c = 0) := by
  obtain ⟨H₁, H₂, ι, hι, -⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hspan := IsDiagramOf.degree_eq_sum (D := D) (o := o) ⟨H₁, H₂, ι, hι⟩
  obtain ⟨φ, f, c, hf, hc⟩ := exists_isDomain_of_span hspan x y
  rcases Nat.lt_or_ge D.d 2 with hd | hd
  · obtain ⟨μ, hμ, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1
    exact ⟨φ, f, c, μ, hf, hμ, hc, fun h => absurd h (by omega)⟩
  · obtain ⟨ψ, g, hg, hgw⟩ := exists_isDomain_apply_w hd φ fun _ => 0
    obtain ⟨μ, hμ, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).1
    exact ⟨ψ, g, 0, μ, hg, hμ, hgw, fun _ => rfl⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
