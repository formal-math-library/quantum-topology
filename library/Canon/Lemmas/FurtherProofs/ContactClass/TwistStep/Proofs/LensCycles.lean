/-
Paths for which a based diagram with a table of lenses has differential zero.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles

/-!
# Cycles of lenses

A based diagram with one circle more than basepoints in each family whose regions off the
basepoints are lenses has differential zero for regular paths near the complex structure.

## Main results

* `FurtherProofs.ContactClass.exists_path_of_lensTable`: such paths.
-/

open Set Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData AnalyticData
open FloerAnalysis.Isotopy (lensQuarter)
open FloerTheory.BorderedUniqueness (IsRegularBothWays holdsForGenericPath_isRegularBothWays)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Paths for which a diagram of lenses has differential zero.** -/
theorem exists_path_of_lensTable {D : BasedDiagram} (hD : D.d + 1 = D.genus + D.k) {n : ℕ}
    (hn : 0 < n → 2 ≤ D.d)
    (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (Fin n × Bool)
      ((Fin n × Bool) ⊕ Unit))
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (E : AnalyticData D)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))) :
    ∃ J ∈ O, E.IsPath J ∧ IsRegularBothWays D J ∧ D.hatDifferential J = 0 := by
  let P : PointedDiagram :=
    { genus := D.genus
      k := D.k
      d := D.d
      d_add_one := hD
      d_pos := D.d_pos
      Surface := D.Surface
      isOfType := D.isOfType
      lower := D.lower
      upper := D.upper
      w := D.w
      lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
      upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
      lower_disjoint := D.lower_disjoint
      upper_disjoint := D.upper_disjoint
      transverse := D.transverse
      w_injective := D.w_injective
      w_notMem := D.w_notMem
      lower_component := D.lower_component
      upper_component := D.upper_component }
  let A : FloerAnalysis.AnalyticData P :=
    { marked := E.marked
      nearDiagonal := E.nearDiagonal
      metric := E.metric
      isData := E.isData
      meetsEveryRegion := E.meetsEveryRegion
      disjoint_closure := E.disjoint_closure
      w_mem := E.w_mem }
  have h0 : E.HoldsForGenericPath fun J => D.hatDifferential J = 0 :=
    Isotopy.LensTable.holdsForGenericPath_eq_zero P hn T hq hq' A
  obtain ⟨J, hJ, hp, hz, hr⟩ := E.toNearlySymmetricData.exists_generic_near_complexStructure
    (NearlySymmetricData.HoldsForGenericPath.and h0 (holdsForGenericPath_isRegularBothWays E)) hO
  exact ⟨J, hJ, hp, hr, hz⟩

end FurtherProofs.ContactClass

end
