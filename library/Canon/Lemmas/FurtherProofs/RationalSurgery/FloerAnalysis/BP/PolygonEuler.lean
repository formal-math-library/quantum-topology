/-
The Euler measure of a domain made of squares and one bigon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# Squares and one bigon

An indicator function that is constant on regions, and whose regions are squares except one bigon,
has Euler measure one half.

## Main results

* `FloerAnalysis.BP.cornerCount_of_isPolygonRegion`: the corners of a polygon region.
* `FloerAnalysis.BP.eulerMeasure_indicator_squares_bigon`: the Euler measure.
-/

open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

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

/-- **Squares and one bigon** have Euler measure one half: if the part of a set off the circles
is the union of finitely many squares and one bigon, so has its indicator function. -/
theorem eulerMeasure_indicator_squares_bigon {G B : Set D.Surface} {T : Finset (Set D.Surface)}
    (hB : IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 2 B)
    (hT : ∀ C ∈ T, IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 4 C)
    (hG : ∀ q ∉ circleSet D.lower ∪ circleSet D.upper, q ∈ G ↔ q ∈ B ∨ ∃ C ∈ T, q ∈ C) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (G.indicator 1) = 1 / 2 := by
  classical
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  obtain ⟨hBr, hBc⟩ := cornerCount_of_isPolygonRegion hB
  have hBT : B ∉ T := fun h => by
    have := (cornerCount_of_isPolygonRegion (hT B h)).2
    omega
  have hval : ∀ C ∈ insert B T, regionValue (G.indicator (1 : D.Surface → ℤ)) C = 1 := by
    intro C hC
    have hCr : C ∈ regions a b := by
      rcases Finset.mem_insert.1 hC with rfl | h
      exacts [hBr, (cornerCount_of_isPolygonRegion (hT C h)).1]
    obtain ⟨y, hy, rfl⟩ := hCr
    have hne : (connectedComponentIn (offCurves a b) y).Nonempty :=
      ⟨y, mem_connectedComponentIn hy⟩
    rw [regionValue, dif_pos hne]
    refine indicator_of_mem ?_ _
    refine (hG _ (connectedComponentIn_subset _ _ hne.some_mem)).2 ?_
    rcases Finset.mem_insert.1 hC with h | h
    exacts [Or.inl (h ▸ hne.some_mem), Or.inr ⟨_, h, hne.some_mem⟩]
  rw [eulerMeasure, finsum_mem_eq_sum_of_subset _ (t := insert B T) ?_ ?_,
    Finset.sum_insert hBT, Finset.sum_eq_zero fun C hC => ?_]
  · rw [hval B (Finset.mem_insert_self B T), hBc,
      Cells.eulerCharacteristic_of_homeomorph_ball (isPolygonRegion_iff_forall.1 hB).2.1]
    norm_num
  · rw [hval C (Finset.mem_insert_of_mem hC), (cornerCount_of_isPolygonRegion (hT C hC)).2,
      Cells.eulerCharacteristic_of_homeomorph_ball (isPolygonRegion_iff_forall.1 (hT C hC)).2.1]
    norm_num
  · rintro C ⟨⟨y, hy, rfl⟩, hne⟩
    by_contra hC
    have hne' : (connectedComponentIn (offCurves a b) y).Nonempty :=
      ⟨y, mem_connectedComponentIn hy⟩
    refine hne ?_
    dsimp only
    rw [regionValue, dif_pos hne', indicator_of_notMem, Int.cast_zero, zero_mul]
    intro hin
    have hx := hne'.some_mem
    rcases (hG _ (connectedComponentIn_subset _ _ hx)).1 hin with h | ⟨C, hCT, h⟩
    · obtain ⟨z, -, rfl⟩ := hBr
      refine hC (Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl ?_)))
      rw [connectedComponentIn_eq hx, ← connectedComponentIn_eq h]
    · obtain ⟨z, -, rfl⟩ := (cornerCount_of_isPolygonRegion (hT C hCT)).1
      refine hC (Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_))
      rwa [connectedComponentIn_eq hx, ← connectedComponentIn_eq h]
  · intro C hC
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | h
    exacts [hBr, (cornerCount_of_isPolygonRegion (hT C h)).1]

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
