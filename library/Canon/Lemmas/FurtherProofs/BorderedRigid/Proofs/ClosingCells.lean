/-
Rigid domains of a nice bordered diagram with a closing are cells.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Missing
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Piece
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.ClosingPolygon

/-!
# Cells from closed up diagrams

The polygon of a rigid domain in a closed up diagram gives a cell of the diagram: without chords
the polygon misses the chart at the puncture, and with one chord it has a corner at an end and
reads the sectors of the chord.

## Main results

* `FurtherProofs.BorderedRigid.IsClosing.nonempty_cell_nil`: without chords.
* `FurtherProofs.BorderedRigid.IsClosing.nonempty_cell_chord`: with one chord.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing SymmetricProductSpace FloerTheory

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}

/-- **A polygon away from the puncture is a cell.**  An empty bigon or square of a closed surface
that lies in a piece and misses its chart at the puncture is a cell of the piece. -/
theorem nonempty_cell_of_missing [Nonempty Y] {ι : OpenPartialHomeomorph H.Surface Y}
    {P : CurvePair Y d} {f : Y → ℤ} {x y : H.Generator} {z w : SymmetricProductSpace Y d} {r : ℕ}
    (hr : r = 1 ∨ r = 2) {C : NICE.DiscChart Y} {g : ℂ → Y} (hg : P.IsPolygonDisc f g)
    (hC : NICE.IsParametrisationOf C g)
    (hM : ∀ e, P.IsPolygonDisc f e → MissingPolygon H ι P f e z w x y)
    (hcard : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * r)
    (hempty : ∀ q, q ∈ points z ∨ q ∈ points w → q ∉ interior (P.polygonSet f))
    (hquarter : ∀ q ∈ H.alphaSet ∩ H.betaSet, ∀ p : P.Crossing, P.IsCorner f p → (p : Y) = ι q →
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H ι f) q = 1 / 4)
    (hI : H.embeddedIndex x y (pieceDomain H ι f) [] = 1) :
    Nonempty (BorderedNice.Cell H x y [] (pieceDomain H ι f)) := by
  have hC' : P.IsPolygonDisc f C.param :=
    { hg with
      continuousOn := C.continuous_param.continuousOn
      injOn := C.injOn
      image_closedBall := hC.image_closedBall.trans hg.image_closedBall
      image_sphere := hC.image_sphere.trans hg.image_sphere }
  have h := hM _ hC'
  rcases hr with rfl | rfl
  · obtain ⟨M, hMC⟩ := hg.exists_bigonModel hC h.first_mem h.second_mem h.defect hempty hcard
    subst hMC
    refine h.exists_cell (s := 1) (.inl rfl)
      (θ := fun i => if i = 0 then M.φ₀ else if i = 1 then M.φ₁ else M.φ₀ + 2 * π)
      (R := M.rest) ?_ rfl ?_ ?_ ?_ ?_ ?_ hquarter hI
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [M.lt, M.lt']
    · exact fun q hq => hC'.image_closedBall ▸ M.rest_notMem q hq
    · intro q
      rw [M.points_eq, Multiset.mem_cons]
      simp
    · intro q
      rw [M.points_eq', Multiset.mem_cons]
      simp
    · intro i hi t ht
      obtain rfl : i = 0 := by omega
      exact mem_iUnion.2 ⟨M.i, M.side _ ⟨t, ht, rfl⟩⟩
    · intro i hi t ht
      obtain rfl : i = 0 := by omega
      exact mem_iUnion.2 ⟨M.j, M.side' _ ⟨t, ht, rfl⟩⟩
  · obtain ⟨M, hMC⟩ := hg.exists_squareModel hC h.first_mem h.second_mem h.defect hempty hcard
    subst hMC
    set K := M.corners
    refine h.exists_cell (s := 2) (.inr rfl)
      (θ := fun i => if i = 0 then K.θ₀ else if i = 1 then K.θ₁ else if i = 2 then K.θ₂
        else if i = 3 then K.θ₃ else K.θ₀ + 2 * π)
      (R := M.rest) ?_ rfl ?_ ?_ ?_ ?_ ?_ hquarter hI
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [K.h01, K.h12, K.h23, K.h30]
    · exact fun q hq => hC'.image_closedBall ▸ M.rest_notMem q hq
    · intro q
      rw [M.points_eq, Multiset.mem_cons, Multiset.mem_cons, ← or_assoc]
      refine or_congr_left ⟨fun h => h.elim (fun h => ⟨0, by omega, by simpa using h⟩)
        fun h => ⟨1, by omega, by simpa using h⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [K]
    · intro q
      rw [M.points_eq', Multiset.mem_cons, Multiset.mem_cons, ← or_assoc]
      refine or_congr_left ⟨fun h => h.elim (fun h => ⟨0, by omega, by simpa using h⟩)
        fun h => ⟨1, by omega, by simpa using h⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [K]
    · intro i hi t ht
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact mem_iUnion.2 ⟨M.i, M.side₀ _ ⟨t, ht, rfl⟩⟩
      · exact mem_iUnion.2 ⟨M.j, M.side₂ _ ⟨t, ht, rfl⟩⟩
    · intro i hi t ht
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact mem_iUnion.2 ⟨M.k, M.side₁ _ ⟨t, ht, rfl⟩⟩
      · exact mem_iUnion.2 ⟨M.l, M.side₃ _ ⟨t, ht, rfl⟩⟩

variable {s e : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {c : Fin (4 * k) → Y}
  {x y : H.Generator} {i j : Fin (4 * k)} {z w : SymmetricProductSpace Y d} {n : H.Surface → ℤ}

namespace IsClosing

variable (h : IsClosing H s e P c) [CompactSpace Y] [PreconnectedSpace Y]
  (hnice : IsNiceBordered H)
include h hnice

/-- **A rigid domain without chords is a cell**, if the generators are completed by the same end. -/
theorem nonempty_cell_nil (hn : n ∈ rigidDomains H x y [])
    (hp : IsClosedPair s e P c x y i i z w) : Nonempty (BorderedNice.Cell H x y [] n) := by
  obtain ⟨h0, hpos, hprof, hI⟩ := hn
  simp only [sectorProfile_nil, Nat.cast_zero] at hprof
  have hsec : ∀ q : Fin (4 * k), n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc) =
      (if q = i then 1 else 0) - if q = i then 1 else 0 := fun q => by
    rw [hprof, hprof, sub_self, sub_self]
  obtain ⟨r, hr, C, g, hg, hC, hcard, hempty, hquarter⟩ :=
    h.exists_polygon hpos h0 hp hsec hnice (by rw [hI]; simp [hprof])
  have hpd := h.pieceDomain_extend hpos.eq_on_regions h0
  have : Nonempty Y := ⟨c i⟩
  rw [← hpd]
  refine nonempty_cell_of_missing hr hg hC (fun e' he' => ⟨h.piece, he', hp.first_mem,
    hp.second_mem, h.hasDefect hpos h0 hp hsec, fun q hq hne => ?_, fun j => ?_, hp.first_iff,
    hp.second_iff, fun a ha => ?_⟩) hcard hempty (fun q hq p hpc hpq => ?_) (by rwa [hpd])
  · have hqs : q ∈ s.target := by_contra fun hs => hne (indicator_of_notMem hs _)
    obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hq hqs
    rw [extend_apply (h.mem_source ha)] at hne
    have hsrc : a ∉ H.endChart.source := fun hs => hne (by
      have hla := H.endChart.left_inv hs
      have hna := norm_chart_lt hs
      have h0 : 0 < ‖H.endChart a‖ := norm_pos_iff.2 fun h' => ha (.inl (.inl (.inl (by
        rw [← hla, h', symm_zero]; rfl))))
      obtain ⟨θ, hθ, he⟩ := exists_turn_angle (H.endChart a)
      obtain ⟨l, hl⟩ := exists_inSector H.angle_spec.1 hθ fun q hq => ha (.inl (by
        rw [← hla, he, hq]; exact ray_mem_alphaSet H ⟨h0.le, hna⟩ q))
      have hv := (apply_inSector H hpos.eq_on_regions ⟨h0, hna⟩ hl).2
      rwa [← he, hla, hprof] at hv)
    have hd := notMem_disc H hsrc (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨a, hd, (h.eq_piece a hd).symm⟩
  · rw [hpd, hprof]
  · rw [hpd, hpos.baseRay a ha]
  · rw [hpd, ← h.pointMeasureAt_piece hpos.eq_on_regions h0 hq, ← hpq]
    exact hquarter p hpc

/-- **A rigid domain with one chord is a cell**, if the generators are completed by the ends of
the chord. -/
theorem nonempty_cell_chord {q : Fin (4 * k) × Fin (4 * k)} (hq : q.1 < q.2)
    (hn : n ∈ rigidDomains H x y [{q}]) (hp : IsClosedPair s e P c x y q.2 q.1 z w) :
    Nonempty (BorderedNice.Cell H x y [{q}] n) := by
  obtain ⟨h0, hpos, hprof, hI⟩ := hn
  have hval : ∀ l, n (H.sectorPoint l) = if (q.1 : ℕ) < l ∧ (l : ℕ) ≤ q.2 then 1 else 0 :=
    fun l => by
      rw [hprof, sectorProfile_singleton]
      split_ifs <;> rfl
  have hlt : (q.1 : ℕ) < q.2 := hq
  have hsec : ∀ p : Fin (4 * k), n (H.sectorPoint p.succ) - n (H.sectorPoint p.castSucc) =
      (if p = q.1 then 1 else 0) - if p = q.2 then 1 else 0 := fun p => by
    rw [hval, hval, Fin.val_succ, Fin.val_castSucc]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  obtain ⟨r, hr, C, g, hg, -, hcard, hempty, hquarter⟩ := h.exists_polygon hpos h0 hp hsec hnice (by
    rw [embeddedIndex_singleton x y n hq] at hI
    rw [← hI, hval, hval, hval, hval, Fin.val_succ, Fin.val_castSucc, Fin.val_succ,
      Fin.val_castSucc, if_pos ⟨hlt, le_rfl⟩, if_neg (by omega), if_neg (by omega),
      if_pos ⟨by omega, by omega⟩]
    norm_num)
  have hpd := h.pieceDomain_extend hpos.eq_on_regions h0
  have hdef := h.hasDefect hpos h0 hp hsec
  have hP : PiecePolygon H e P (extend s n) q g z w x y :=
    ⟨⟨h.piece, hg.const, hq, fun l => by rw [hpd, hprof]⟩, hg, hp.first_mem, hp.second_mem, hdef,
      hempty, hp.first_iff, hp.second_iff, fun a ha => by rw [hpd, hpos.baseRay a ha]⟩
  have hout : P.IsCorner (extend s n) ⟨c q.1, h.end_mem_crossings q.1⟩ := by_contra fun hnc =>
    hlt.ne (congrArg Fin.val ((hp.first_end q.1).1
      ((hg.mem_iff_of_not_isCorner hdef hnc).2 ((hp.second_end q.1).2 rfl))))
  obtain ⟨-, -, -, -, -, -, hcell⟩ := hP.exists_cell (by omega) hcard
    ⟨_, hout, fun a ha hac => h.notMem_target q.1
      (by rw [← show e a = c q.1 from hac]; exact h.piece_mem_target ha)⟩ fun a ha p hpc hpa => by
        rw [hpd, ← h.pointMeasureAt_piece hpos.eq_on_regions h0 ha, ← hpa]
        exact hquarter p hpc
  rw [hpd] at hcell
  exact hcell hI

end IsClosing

end FurtherProofs.BorderedRigid
