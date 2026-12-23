/-
An isolated generator detects a group of hat grid homology.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.KnotFloer.GenusDetection.IsolatedState
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.KnotHatModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.PresentationExists

/-!
# Isolated generators in grid homology

The hat complex of a doubly pointed diagram is the hat complex of the grid diagrams of its knot,
so the level of an isolated generator, in the absolute grading, carries hat grid homology.

## Main results

* `FloerAnalysis.Grid.exists_isHatKnotComplex_of_isolated`: the complex with the level.
-/

open Set HeegaardFloer GridConcordance
open Grid (Diagram)
open Metric (sphere)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid

/-- A hat complex of the knot on the generators of a diagram with analytic data, with homology at
the level of an isolated generator. -/
theorem exists_isHatKnotComplex_of_isolated
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : PointedDiagram)
    (hk : D.k = 1) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D)
    (x₀ : D.Generator)
    (hout : ∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    (hin : ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x₀)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0) :
    ∃ (C : GridConcordance.FilteredComplex) (e : C.Generator ≃ D.Generator),
      IsHatKnotComplex K C ∧
        (∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m) ∧
        D.IsLevel (Set.finite_range z).toFinset (C.level ∘ e.symm) ∧
        C.level (e.symm x₀) ∈ levelSupport C := by
  obtain ⟨n, G₀, -, hG₀⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG₀
  obtain ⟨m, rfl⟩ := hG₀.exists_add_two
  obtain ⟨hG, hcmp⟩ := exists_gridComparison hG₀
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    (fun D A h => counts_in_nice_diagrams_polygonDomain D A h)
    (fun D z hD hA data D' hk' z' hD' hA' data' =>
      hatComplex_equivalent_tensor_vPower_proved K D z hD hA data D' hk' z' hD' hA' data')
  obtain ⟨J, hJ, C, hC, hCK⟩ := exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.toNearlySymmetricData.holdsForGenericPath_isPath_and
      (holdsForGenericPath_exists_isHatKnotComplex hG hcmp
        areEquivalentForGenericPaths_of_offCurves h₀ D hk z hK A.toNearlySymmetricData
        A.disjoint_closure))
  obtain ⟨e, hM, hL, hd⟩ := hC
  exact ⟨C, e, hCK, hM, hL, level_mem_levelSupport_of_isolated hk
    (vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK) A.toNearlySymmetricData hJ x₀ hout hin
    e hL hd⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
