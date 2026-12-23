/-
Niceness of identified bordered diagrams with a sphere as boundary.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Nice
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedSectors

/-!
# Niceness under identifications, for a sphere as boundary

Without arcs the chart at the puncture lies in one region, that of the basepoint.  So an
identification of two diagrams that is smooth off the punctures keeps niceness.

## Main results

* `FurtherProofs.BorderedSphere.isNiceBordered_of_endMatch`: niceness is kept.
-/

open scoped Topology Real
open Set Metric Function HeegaardFloer Manifold3 BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness FurtherProofs.BorderedInvariance

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {H T : AnalyticBorderedDiagram Z}

/-- A region that misses the direction of the basepoint misses the chart. -/
theorem disjoint_source {x : H.Surface}
    (h : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.baseRay) :
    Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.endChart.source := by
  have hoff : endSector H (-(2 * π)) (2 * π) ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨v, ⟨hr, -⟩, rfl⟩ hm
    obtain ⟨q, -⟩ := (chartPolar_mem_curves_iff hr).1 hm
    exact q.elim0
  refine disjoint_left.2 fun y hy hys => disjoint_left.1 h ?_
    (show H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay from ⟨1 / 2, by norm_num, rfl⟩)
  have hyp : y ≠ H.puncture := fun e =>
    connectedComponentIn_subset _ _ hy (.inl (.inl (.inl e)))
  rw [connectedComponentIn_eq hy]
  refine (isPreconnected_endSector _ _).subset_connectedComponentIn
    (mem_endSector_of_mem_source hys hyp) hoff ⟨(1 / 2, 0), ⟨by norm_num, ?_⟩, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · simp [chartPolar]

/-- **Niceness is kept.** -/
theorem isNiceBordered_of_endMatch (e : EndMatch H T) (hH : IsNiceBordered H) :
    IsNiceBordered T := by
  classical
  refine ⟨fun p hp => T.exists_isCrossingChart hp, fun y hy hbase => ?_⟩
  obtain ⟨x, rfl⟩ := e.map.surjective y
  have himage := e.image_region (e.map_mem_curves_iff.not.1 hy)
  rw [e.map_mem_curves_iff] at hy
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  -- the indicator of the region shows that it misses the direction of the basepoint
  have hbase' : Disjoint R H.baseRay := by
    refine disjoint_left.2 fun a ha har => ?_
    set n : H.Surface → ℤ := indicator R 1
    have hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
        ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a := fun a ha b hb => by
      have h : b ∈ R ↔ a ∈ R := ⟨fun h => by
        simp only [R] at h ⊢
        rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hb]
        exact mem_connectedComponentIn ha, fun h => by
        simp only [R] at h ⊢
        rwa [connectedComponentIn_eq h]⟩
      simp only [n, indicator_apply, h, Pi.one_apply]
    have hr : T.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ T.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    have h1 : n (e.map.symm (T.endChart.symm ((1 / 2 : ℝ) : ℂ))) = 1 := by
      rw [apply_baseRay T (e.apply_symm_eq hn) hr, e.apply_sectorPoint hn, ← apply_baseRay H hn har]
      exact indicator_of_mem ha _
    refine disjoint_left.1 hbase ?_ hr
    rw [← himage]
    refine ⟨_, ?_, e.map.apply_symm_apply _⟩
    by_contra h
    exact zero_ne_one ((indicator_of_notMem h _).symm.trans h1)
  rcases hH.2 x hy hbase' with ⟨-, ⟨ψ⟩, hcount⟩ | ⟨q, -⟩
  · refine Or.inl ⟨disjoint_source hbase,
      ⟨(Homeomorph.setCongr himage.symm).trans ((e.map.image R).symm.trans ψ)⟩, ?_⟩
    have hcor : ∀ {n}, HasCorners H.alphaSet H.betaSet n R → HasCorners T.alphaSet T.betaSet n
        (connectedComponentIn (T.alphaSet ∪ T.betaSet)ᶜ (e.map x)) := fun {n} hn => by
      rw [← himage, ← e.image_alphaSet, ← e.image_betaSet]
      exact hasCorners_image_homeomorph e.map hn
    exact hcount.imp hcor hcor
  · exact q.elim0

end FurtherProofs.BorderedSphere

end
