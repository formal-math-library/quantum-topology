/-
The degrees of plus homology where nothing is counted, and on the diagram of genus zero.
-/
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GenusZeroDiagram
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The degrees of `HF⁺` where nothing is counted

If no disk is counted between the generators in `G` and their grading has no indeterminacy, the
degrees with a non-zero class are `M x + 2 i` with `x ∈ G` and `i ≥ 0`.  This is so on the diagram
of genus zero of the three-sphere, whose symmetric product is one point.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer

namespace SphereDiagram

/-- In a symmetric product of dimension zero every class has index zero and multiplicity zero. -/
theorem index_eq_zero_and_multiplicity_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S) (z : S)
    {u v : SymmetricProductSpace S 0}
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk a)
      (torus.model SymmetricProductSpace.mk b) u v) :
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 0) ∧
      ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → n = 0 := by
  have := subsingleton_symmetricProduct S
  exact ⟨fun μ => (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1,
    fun n => (PointModel.hasClassMultiplicity_iff _ a b z φ n).1⟩

end SphereDiagram

end FurtherProofs.RationalSurgery.HeegaardFloer
