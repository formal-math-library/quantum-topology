/-
Finite moduli spaces of index one on doubly pointed diagrams, for arbitrary data.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.MinusSquare

/-!
# Finitely many discs of index one at a generic path

Data for nearly symmetric structures need not mark the basepoint of the diagram.  A marked point
in the region of the basepoint has the same multiplicities, so with the basepoint moved there the
data are analytic, the knot diagram keeps its grading `μ - 2 n_w`, and at a path all whose
non-constant discs are regular every class of index one has finitely many discs up to
translation.

## Main results

* `FloerAnalysis.Grid.holdsForGenericPath_hasFiniteModuli`: generic paths have finite moduli.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {z : Fin D.k → D.Surface}

/-- **Generic paths have finite moduli spaces.**  On a doubly pointed diagram of a knot in the
three-sphere, for any data of nearly symmetric structures, every class of index one, whatever its
multiplicity at the basepoint, has finitely many unparametrised discs at a generic path. -/
theorem holdsForGenericPath_hasFiniteModuli (hk : D.k = 1) (hD : D.IsKnotDiagramOf o z K)
    (A : NearlySymmetricData D) (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath (IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) := by
  have hsub : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have i₀ : Fin D.k := ⟨0, by omega⟩
  obtain ⟨M, hM⟩ := exists_relativeMaslov hk hD i₀
  obtain ⟨w', hw'A, hw'⟩ := exists_marked_mem_region D A
  let a : AnalyticData (moveBasepoints D w' hw') :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  have : Subsingleton (Fin (moveBasepoints D w' hw').k) := hsub
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hindex : TR.HasDiscIndex a 3 :=
    TR.hasDiscIndex_of_smooth (by norm_num) (by norm_num) (TR.hasSmoothDiscs a)
  refine TR.holdsForGenericPath_regularDiscs a (p := 3) (by norm_num) (by norm_num) hindex
    fun J hreg => ⟨J.2.1, fun x y φ hφ => ?_⟩
  have hM' : ∀ (x y : (moveBasepoints D w' hw').Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w' i₀) φ n →
          μ - 2 * n = M x - M y := fun x y φ μ n hμ hn => by
    simpa [maslovDifference] using (hM x y φ μ (fun _ => n) hμ fun _ =>
      (isClassMultiplicity_moved D w' hw' i₀ φ n).1 hn).symm
  exact a.finite_unparametrizedModuli_of_grading J.2
    (fun x y φ => TR.moduli_of_regular (by norm_num) (by norm_num) hindex (TR.hasSmoothDiscs a)
      hreg x y φ) i₀ hM' hφ

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
