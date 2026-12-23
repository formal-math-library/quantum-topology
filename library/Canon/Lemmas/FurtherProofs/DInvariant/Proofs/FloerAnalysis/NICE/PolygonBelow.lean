import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.PolygonEuler

/-!
# No flat domains below a union of bigons and squares

Let the regions on which a function is not zero be polygons with at most four corners, and let
every non-zero function below it that is constant on regions have a crossing with non-zero
alternating sum.  A non-negative domain below it has non-negative Euler measure; where it has a
corner one of the two ends of its class has a point, at which its point measure is positive.  So
its index is positive unless it is zero.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Cells.hasNoFlatDomainsBelow_of_polygons`.
-/

noncomputable section

open Set HeegaardFloer HeegaardFloer.CurveFamily

namespace FurtherProofs.DInvariant.FloerAnalysis.Cells

open _root_.FloerAnalysis _root_.FloerAnalysis.Cells

variable {D : PointedDiagram} {f g : D.Surface → ℤ}

/-- A non-negative function whose regions are polygons with at most four corners has non-negative
Euler measure. -/
theorem eulerMeasure_nonneg_of_polygons
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g q)
    (hreg : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q ≠ 0 →
      ∃ n ≤ 4, Manifold3.IsPolygonRegion univ (Manifold3.circleSet D.lower)
        (Manifold3.circleSet D.upper) n
        (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q)) :
    0 ≤ eulerMeasure (range ∘ D.lower) (range ∘ D.upper) g := by
  refine finsum_nonneg fun R => finsum_nonneg fun hR => ?_
  obtain ⟨y, hy, rfl⟩ := hR
  set R := connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) y
  have hne : R.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have hz : hne.some ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    connectedComponentIn_subset _ _ hne.some_mem
  rw [regionValue, dif_pos hne]
  rcases eq_or_ne (g hne.some) 0 with h0 | h0
  · simp [h0]
  · obtain ⟨n, hn, hpoly⟩ := hreg _ hz h0
    rw [← connectedComponentIn_eq hne.some_mem] at hpoly
    rw [(BP.cornerCount_of_isPolygonRegion hpoly).2,
      eulerCharacteristic_of_homeomorph_ball hpoly.2.1]
    have : (n : ℚ) ≤ 4 := by exact_mod_cast hn
    exact mul_nonneg (by exact_mod_cast hpos _ hz) (by push_cast; linarith)

/-- **No flat domains below a union of bigons and squares** on which every non-zero function
below it has a corner. -/
theorem hasNoFlatDomainsBelow_of_polygons
    (hreg : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≠ 0 →
      ∃ n ≤ 4, Manifold3.IsPolygonRegion univ (Manifold3.circleSet D.lower)
        (Manifold3.circleSet D.upper) n
        (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q))
    (hcorner : ∀ g : D.Surface → ℤ, (cellPair D).IsRegionConstant g →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g q ∧ g q ≤ f q) →
      (∃ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q ≠ 0) →
      ∃ p c, Manifold3.IsCrossingChart univ (curveUnion (range ∘ D.lower))
        (curveUnion (range ∘ D.upper)) p c ∧ CornerChart.alternatingSum g c ≠ 0) :
    HasNoFlatDomainsBelow D f := by
  classical
  intro x y φ g μ hg _ hpos hle hμ hμ0
  set P := cellPair D
  have hrc : P.IsRegionConstant g := CurvePair.isRegionConstant_of_isDomain hg
  suffices h0 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = 0 from
    ⟨h0, eq_of_dartValue_eq_zero hg (funext fun e => h0 _ (P.cornerPoint_mem_off e))⟩
  by_contra! hne
  obtain ⟨p, c, hc, halt⟩ := hcorner g hrc (fun q hq => ⟨hpos q hq, hle q hq⟩) hne
  have hp : p ∈ P.crossings := P.isCrossing_iff.1 ⟨c, hc⟩
  -- the alternating sum at the corner is that of the values on the corners
  have hd : CornerChart.alternatingSum g (CornerChart.onUniv (P.frame ⟨p, hp⟩).chart) ≠ 0 := by
    rcases CornerChart.alternatingSum_eq_or_neg (A := P.union false) (B := P.union true) (f := g)
      (fun q hq r hr => hrc q hq r hr) hc (P.isCrossingChart_frame ⟨p, hp⟩) with h | h <;> omega
  simp only [CornerChart.alternatingSum, CurvePair.quadrantPoint_frame] at hd
  -- so an end of the class has a point there, with a positive point measure
  have hdef := CurvePair.dartValue_defect (P := P) hg ⟨p, hp⟩
  have hnn : ∀ j, 0 ≤ P.dartValue g (⟨p, hp⟩, j) := fun j => hpos _ (P.cornerPoint_mem_off _)
  have hm : 0 < pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g p := by
    have h4 : ∑ j, P.dartValue g (⟨p, hp⟩, j) = P.dartValue g (⟨p, hp⟩, 0) +
        P.dartValue g (⟨p, hp⟩, 1) + P.dartValue g (⟨p, hp⟩, 2) + P.dartValue g (⟨p, hp⟩, 3) :=
      Fin.sum_univ_four fun j => P.dartValue g (⟨p, hp⟩, j)
    have hsum : 0 < ∑ j, P.dartValue g (⟨p, hp⟩, j) := by
      have := hnn 0
      have := hnn 1
      have := hnn 2
      have := hnn 3
      simp only [CurvePair.dartValue] at *
      omega
    rw [show pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g p = _ from
      CurvePair.pointMeasureAt_eq (P := P) hrc ⟨p, hp⟩]
    exact div_pos (by exact_mod_cast hsum) (by norm_num)
  have hnonneg : ∀ q : D.Surface, 0 ≤ pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g q := by
    intro q
    rw [pointMeasureAt]
    split
    · rename_i hq
      exact div_nonneg (Finset.sum_nonneg fun j _ => Int.cast_nonneg <| hpos _ <|
        quadrantPoint_mem_offCurves (Classical.choose_spec hq) j) (by norm_num)
    · exact le_rfl
  have hpt : p ∈ SymmetricProductSpace.points x.1 ∨ p ∈ SymmetricProductSpace.points y.1 := by
    by_contra! h
    rw [Multiset.count_eq_zero_of_notMem h.1, Multiset.count_eq_zero_of_notMem h.2] at hdef
    simp only [CurvePair.dartValue] at hdef
    omega
  have hme : ∀ z : SymmetricProductSpace D.Surface D.d,
      0 ≤ pointMeasure (range ∘ D.lower) (range ∘ D.upper) g z := fun z =>
    Multiset.sum_nonneg fun a ha => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 ha
      exact hnonneg q
  have hge : ∀ z : SymmetricProductSpace D.Surface D.d, p ∈ SymmetricProductSpace.points z →
      0 < pointMeasure (range ∘ D.lower) (range ∘ D.upper) g z := fun z hz => by
    refine hm.trans_le ?_
    rw [pointMeasure]
    refine Multiset.single_le_sum (fun a ha => ?_) _ (Multiset.mem_map_of_mem _ hz)
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 ha
    exact hnonneg q
  have he : 0 ≤ eulerMeasure (range ∘ D.lower) (range ∘ D.upper) g :=
    eulerMeasure_nonneg_of_polygons hpos fun q hq h =>
      hreg q hq fun h' => h (le_antisymm ((hle q hq).trans h'.le) (hpos q hq))
  have hμ' : (μ : ℚ) ≤ 0 := by exact_mod_cast hμ0
  rcases hpt with h | h
  · linarith [hge _ h, hme y.1]
  · linarith [hge _ h, hme x.1]

end FurtherProofs.DInvariant.FloerAnalysis.Cells

end
