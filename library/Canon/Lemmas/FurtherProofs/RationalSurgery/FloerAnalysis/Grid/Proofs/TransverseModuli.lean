/-
Transversally cut out moduli spaces of a pointed diagram at a generic path.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Transverse.RegularClass

/-!
# Transversally cut out moduli spaces at a generic path

For a generic nearly symmetric path every non-constant disc between generators is regular, and a
disc of Maslov index one is not constant.  So the moduli space of every class of index one is cut
out transversally: at each of its discs the linearised equation is onto on exponentially decaying
sections.  The marked points of the data need not contain the basepoints, since these can be moved
inside their regions to marked points, which changes neither tori nor classes.

## Main results

* `FloerAnalysis.Grid.hasTransverseModuli_of_regularDiscs`: at a path whose discs are regular.
* `FloerAnalysis.Grid.holdsForGenericPath_hasTransverseModuli`: at a generic path.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regular discs make the moduli spaces of index one transversally cut out.** -/
theorem hasTransverseModuli_of_regularDiscs (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (J : A.PathsOf)
    (hreg : ∀ x y u, TR.IsDisc A J x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) :
    IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 := by
  intro x y φ hμ u hu
  obtain ⟨hJ, hw, hφ, hol⟩ := hu
  have hne := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    x.2 (μ := 1) hμ one_ne_zero hw hφ
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u ⟨hw, hol⟩
  subst hφ
  exact Transverse.exists_transverse_stripRep hp hp' hJ hw hol hsm hends
    (hreg x y u ⟨hw, hol⟩ hne) fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J

/-- **Generic transversality.**  For a generic path of nearly symmetric data the moduli space of
every class of Maslov index one is cut out transversally. -/
theorem holdsForGenericPath_hasTransverseModuli (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath (IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) := by
  obtain ⟨w', hw'm, hw'⟩ := exists_marked_mem_region D A
  let B : AnalyticData (moveBasepoints D w' hw') :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'm }
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact TR.holdsForGenericPath_regularDiscs B hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs B))
    fun J hreg => hasTransverseModuli_of_regularDiscs B hp hp' J hreg

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
