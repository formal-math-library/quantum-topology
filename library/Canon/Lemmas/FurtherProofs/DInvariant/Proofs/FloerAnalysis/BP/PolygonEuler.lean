import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# Squares and one bigon

An indicator function that is constant on regions, and whose regions are squares except one bigon,
has Euler measure one half.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.BP.cornerCount_of_isPolygonRegion`: the corners of a
  polygon region. -/

open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis

variable {D : PointedDiagram}

/-- A polygon region of a diagram is a region with as many corners as the polygon. -/
theorem cornerCount_of_isPolygonRegion {n : ℕ} {G : Set D.Surface}
    (h : IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n G) :
    G ∈ regions (range ∘ D.lower) (range ∘ D.upper) ∧
      FloerAnalysis.cornerCount (range ∘ D.lower) (range ∘ D.upper) G = n := by
  classical
  obtain ⟨⟨y, hy, hG⟩, -, -, hall⟩ := isPolygonRegion_iff_forall.1 h
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  have hoff : offCurves a b = univ \ (circleSet D.lower ∪ circleSet D.upper) :=
    compl_eq_univ_sdiff _
  have hmem : G ∈ regions a b := ⟨y, hoff ▸ hy, by rw [hG, hoff]⟩
  refine ⟨hmem, ?_⟩
  rw [IND.cornerCount_eq_ncard hmem (fun p => crossingChart p.2)
    fun p => Classical.choose_spec p.2]
  set e : {p : D.Surface // IsCrossing a b p} ≃
      (circleSet D.lower ∩ circleSet D.upper : Set D.Surface) :=
    Equiv.subtypeEquivRight fun p => ⟨fun ⟨c, hc⟩ => by
      have h0 := hc.2.2 0 (mem_ball_self one_pos)
      rw [hc.2.1] at h0
      exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩, fun hp => D.exists_isCrossingChart hp⟩
  have hchart : ∀ p, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p.1
      (crossingChart (e.symm p).2) := fun p => Classical.choose_spec (e.symm p).2
  rw [Set.ncard, ← ((e.prodCongr (Equiv.refl (ZMod 4))).injective).encard_image,
    ← ENat.toNat_natCast n, ← hall _ hchart]
  refine congrArg (fun T => (Set.encard T).toNat) (ext fun ⟨p, j⟩ => ⟨?_, fun hp => ?_⟩)
  · rintro ⟨⟨q, j'⟩, hq, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    show cornerSet (crossingChart (e.symm (e q)).2) j' ⊆ G
    rw [Equiv.symm_apply_apply]
    simp only [mem_ofPred_eq, hG] at hq ⊢
    exact ((Classical.choose_spec q.2).cornerSet_subset_iff j' y).2
      ⟨_, ⟨_, CornerChart.middle_mem_sector j', rfl⟩, hq⟩
  · exact ⟨(e.symm p, j), hp ⟨_, CornerChart.middle_mem_sector j, rfl⟩, by simp⟩

end FurtherProofs.DInvariant.FloerAnalysis.BP

end
