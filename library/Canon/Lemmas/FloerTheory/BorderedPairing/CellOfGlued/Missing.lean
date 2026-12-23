/-
A polygon away from the sectors of a piece is a cell of the piece.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Piece

/-!
# A polygon away from the puncture

A polygon whose coefficients are zero outside a piece and in its sectors at the puncture lies
outside the chart at the puncture.  With its corners alternately at the two ends and its sides
alternately on the two families it is a cell of the piece without chords.

## Main results

* `FloerTheory.BorderedPairing.MissingPolygon.exists_cell`: the cell.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis BorderedFloer
  BorderedFloer.Gluing FloerAnalysis.Cells
open FloerAnalysis.NICE (circlePoint norm_circlePoint circlePoint_ne)

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z) {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}

/-- A polygon disc in a surface with a piece, away from the other part and from the sectors, with
ends that restrict to generators of the piece. -/
structure MissingPolygon (ι : OpenPartialHomeomorph H.Surface Y) (P : CurvePair Y d) (f : Y → ℤ)
    (e : ℂ → Y) (x y : SymmetricProductSpace Y d) (x₁ y₁ : H.Generator) : Prop where
  /-- The diagram is a piece. -/
  piece : IsPieceOf H ι (P.union false) (P.union true)
  /-- The polygon. -/
  disc : P.IsPolygonDisc f e
  /-- The first end is a tuple on both families. -/
  first_mem : x ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- So is the second. -/
  second_mem : y ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- The corners are those of a domain. -/
  defect : P.HasDefect x y f
  /-- The coefficients vanish outside the piece. -/
  support : ∀ q ∈ P.off, f q ≠ 0 → ∃ a ∉ H.endChart.symm '' ball 0 (1 / 2), ι a = q
  /-- They vanish in the sectors. -/
  profile : ∀ j, pieceDomain H ι f (H.sectorPoint j) = 0
  /-- The first end in the piece. -/
  first_iff : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points x ↔ q ∈ x₁.1)
  /-- The second end in the piece. -/
  second_iff : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points y ↔ q ∈ y₁.1)
  /-- The basepoint is not covered. -/
  base : ∀ a ∈ H.baseRay, pieceDomain H ι f a = 0

namespace MissingPolygon

variable {H} {ι : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {f : Y → ℤ} {e : ℂ → Y}
  {x y : SymmetricProductSpace Y d} {x₁ y₁ : H.Generator}
  (h : MissingPolygon H ι P f e x y x₁ y₁)
include h

/-- The values of the piece in the chart are zero. -/
theorem value_eq_zero {a : H.Surface} (hs : a ∈ H.endChart.source)
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : pieceDomain H ι f a = 0 := by
  have hn := norm_chart_lt hs
  have hla := H.endChart.left_inv hs
  have h0 : 0 < ‖H.endChart a‖ := norm_pos_iff.2 fun h' => ha (.inl (.inl (.inl (by
    rw [← hla, h', symm_zero]; rfl))))
  obtain ⟨θ, hθ, he⟩ := exists_turn_angle (H.endChart a)
  obtain ⟨j, hj⟩ := exists_inSector H.angle_spec.1 hθ fun q hq => ha (.inl (by
    rw [← hla, he, hq]; exact ray_mem_alphaSet H ⟨h0.le, hn⟩ q))
  have hv := (apply_inSector H (h.piece.pieceDomain_eq_on_regions h.disc.const) ⟨h0, hn⟩ hj).2
  rw [← he, hla, h.profile] at hv
  exact hv

/-- The polygon lies outside the chart. -/
theorem polygonSet_subset : P.polygonSet f ⊆ ι '' H.endChart.sourceᶜ := by
  have hsub : ∀ a ∈ H.endChart.sourceᶜ, a ∈ ι.source := fun a ha =>
    h.piece.mem_source a (notMem_disc H ha (ball_subset_ball (by norm_num)))
  refine closure_minimal ?_ ((H.endChart.open_source.isClosed_compl.isCompact.image_of_continuousOn
    (ι.continuousOn.mono hsub)).isClosed)
  rintro q ⟨hq, hq1⟩
  obtain ⟨a, ha, rfl⟩ := h.support q hq (by rw [hq1]; exact one_ne_zero)
  refine ⟨a, fun hs => ?_, rfl⟩
  have hoff : a ∉ H.alphaSet ∪ H.betaSet := by
    rintro (h' | h')
    · exact (CurvePair.mem_off_iff (P := P)).1 hq false ((h.piece.mem_lower a ha).2 h')
    · exact (CurvePair.mem_off_iff (P := P)).1 hq true ((h.piece.mem_upper a ha).2 h')
  have := h.value_eq_zero hs hoff
  rw [pieceDomain_of_notMem hoff ha, hq1] at this
  exact one_ne_zero this

/-- A point of the closed disc goes to a point outside the chart. -/
theorem exists_preimage {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ a ∉ H.endChart.source, a ∈ ι.source ∧ ι a = e z := by
  obtain ⟨a, ha, he⟩ := h.polygonSet_subset (h.disc.image_closedBall ▸ mem_image_of_mem e hz)
  exact ⟨a, ha, h.piece.mem_source a (notMem_disc H ha (ball_subset_ball (by norm_num))), he⟩

/-- **The cell.**  The corners alternate between the ends, the other points of the ends are off
the polygon, and the sides follow the two families. -/
theorem exists_cell {s : ℕ} (hs : s = 1 ∨ s = 2) {θ : ℕ → ℝ}
    (hlt : ∀ i < 2 * s, θ i < θ (i + 1)) (hlast : θ (2 * s) = θ 0 + 2 * π) {R : Multiset Y}
    (hR : ∀ q ∈ R, q ∉ P.polygonSet f)
    (hx : ∀ q, q ∈ points x ↔ (∃ i < s, q = e (circlePoint (θ (2 * i)))) ∨ q ∈ R)
    (hy : ∀ q, q ∈ points y ↔ (∃ i < s, q = e (circlePoint (θ (2 * i + 1)))) ∨ q ∈ R)
    (hlower : ∀ i < s, ∀ t ∈ Icc (θ (2 * i)) (θ (2 * i + 1)), e (circlePoint t) ∈ P.union false)
    (hupper : ∀ i < s, ∀ t ∈ Icc (θ (2 * i + 1)) (θ (2 * i + 2)),
      e (circlePoint t) ∈ P.union true)
    (hquarter : ∀ q ∈ H.alphaSet ∩ H.betaSet, ∀ p : P.Crossing, P.IsCorner f p → (p : Y) = ι q →
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H ι f) q = 1 / 4)
    (hindex : H.embeddedIndex x₁ y₁ (pieceDomain H ι f) [] = 1) :
    Nonempty (BorderedNice.Cell H x₁ y₁ [] (pieceDomain H ι f)) := by
  classical
  have hd := h.disc
  set p : ℂ → H.Surface := fun z => ι.symm (e z)
  have hp : ∀ z ∈ closedBall (0 : ℂ) 1,
      p z ∉ H.endChart.source ∧ p z ∈ ι.source ∧ ι (p z) = e z := fun z hz => by
    obtain ⟨a, ha, has, hae⟩ := h.exists_preimage hz
    have : p z = a := by simp only [p, ← hae, ι.left_inv has]
    rw [this]
    exact ⟨ha, has, hae⟩
  have hd2 : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun z hz => notMem_disc H (hp z hz).1 (ball_subset_ball (by norm_num))
  have hcp : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (norm_circlePoint u).le
  have hmono : ∀ i j, i ≤ j → j ≤ 2 * s → θ i ≤ θ j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hlt j (by omega)).le
  have hne : ∀ i j, i < j → j < 2 * s → e (circlePoint (θ i)) ≠ e (circlePoint (θ j)) := by
    intro i j hij hj he
    refine circlePoint_ne ((hlt i (by omega)).trans_le (hmono (i + 1) j hij hj.le)) ?_
      (hd.injOn (hcp _) (hcp _) he)
    calc θ j < θ (j + 1) := hlt j hj
      _ ≤ θ (2 * s) := hmono _ _ (by omega) le_rfl
      _ = θ 0 + 2 * π := hlast
      _ ≤ θ i + 2 * π := by linarith [hmono 0 i (Nat.zero_le _) (by omega)]
  have hRe : ∀ i, e (circlePoint (θ i)) ∉ R := fun i hi =>
    hR _ hi (hd.image_closedBall ▸ mem_image_of_mem e (hcp _))
  have hparity : ∀ i < s, ∀ j < s, e (circlePoint (θ (2 * i))) ≠ e (circlePoint (θ (2 * j + 1))) :=
    fun i hi j hj he => by
    rcases lt_or_gt_of_ne (show 2 * i ≠ 2 * j + 1 by omega) with h' | h'
    exacts [hne _ _ h' (by omega) he, hne _ _ h' (by omega) he.symm]
  have hcross : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ P.crossings →
      p z ∈ H.alphaSet ∩ H.betaSet := fun z hz hc =>
    ⟨(h.piece.mem_lower _ (hd2 z hz)).1 (by rw [(hp z hz).2.2]; exact hc.1),
      (h.piece.mem_upper _ (hd2 z hz)).1 (by rw [(hp z hz).2.2]; exact hc.2)⟩
  have hsrc : ∀ q ∈ H.alphaSet ∩ H.betaSet, q ∈ ι.source := fun q hq =>
    h.piece.mem_source q (notMem_disc H (notMem_source_of_crossing hq)
      (ball_subset_ball (by norm_num)))
  -- a corner at an end in the piece
  have hkey : ∀ {z w : SymmetricProductSpace Y d} {z₁ w₁ : H.Generator} {g g' : ℕ → ℕ},
      z ∈ torus (P.circles false) ∩ torus (P.circles true) →
      (∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points z ↔ q ∈ z₁.1)) →
      (∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points w ↔ q ∈ w₁.1)) →
      (∀ q, q ∈ points z ↔ (∃ i < s, q = e (circlePoint (θ (g i)))) ∨ q ∈ R) →
      (∀ q, q ∈ points w ↔ (∃ i < s, q = e (circlePoint (θ (g' i)))) ∨ q ∈ R) →
      (∀ i < s, ∀ j < s, e (circlePoint (θ (g i))) ≠ e (circlePoint (θ (g' j)))) →
      (fun i => p (circlePoint (θ (g i)))) '' Iio s = z₁.1 \ w₁.1 := by
    intro z w z₁ w₁ g g' hz hzi hwi hzp hwp hgg
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨i, hi, rfl⟩
      have hcl := hcp (θ (g i))
      have hez : e (circlePoint (θ (g i))) ∈ points z := (hzp _).2 (.inl ⟨i, hi, rfl⟩)
      have hq := hcross _ hcl (CurvePair.mem_crossings_of_mem_points (P := P) hz hez)
      refine ⟨(hzi _ hq).1 (by rw [(hp _ hcl).2.2]; exact hez), fun hw => ?_⟩
      have := (hwi _ hq).2 hw
      rw [(hp _ hcl).2.2, hwp] at this
      rcases this with ⟨j, hj, he⟩ | hw'
      exacts [hgg i hi j hj he, hRe _ hw']
    · have hqc : q ∈ H.alphaSet ∩ H.betaSet := ⟨(z₁.2.1 hq.1).1.1, (z₁.2.1 hq.1).2⟩
      rcases (hzp _).1 ((hzi q hqc).2 hq.1) with ⟨i, hi, he⟩ | hR'
      · refine ⟨i, hi, ?_⟩
        simp only [p, ← he, ι.left_inv (hsrc q hqc)]
      · exact absurd ((hwi q hqc).1 ((hwp _).2 (.inr hR'))) hq.2
  have hbot := hkey h.first_mem h.first_iff h.second_iff hx hy hparity
  have htop := hkey h.second_mem h.second_iff h.first_iff hy hx
    fun i hi j hj he => hparity j hj i hi he.symm
  -- the image of the open disc
  have himg : p '' ball 0 1 = ι.source ∩ ι ⁻¹' interior (P.polygonSet f) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(hp z (ball_subset_closedBall hz)).2.1, ?_⟩
      rw [mem_preimage, (hp z (ball_subset_closedBall hz)).2.2]
      exact hd.mem_interior hz
    · rintro a ⟨has, ha⟩
      obtain ⟨z, hz, he⟩ := hd.image_closedBall.symm ▸ interior_subset ha
      refine ⟨z, mem_ball_of_mem_interior hd hz (he ▸ ha), ?_⟩
      simp only [p, he, ι.left_inv has]
  refine ⟨⟨s, hs, p, ι.continuousOn_symm.comp hd.continuousOn fun z hz => ?_, ?_,
    himg ▸ ι.isOpen_inter_preimage isOpen_interior, fun a ha => ?_, θ, hlt, hlast, hbot, htop,
    fun i hi t ht => ?_, fun i hi t ht => ?_, fun a ha => ?_, fun a ha => ?_, h.base,
    .inl ⟨rfl, ?_⟩, hindex⟩⟩
  · rw [← (hp z hz).2.2]
    exact ι.map_source (hp z hz).2.1
  · intro z hz w hw he
    refine hd.injOn hz hw ?_
    rw [← (hp z hz).2.2, ← (hp w hw).2.2, he]
  · rw [indicator_apply]
    by_cases has : a ∈ H.endChart.source
    · rw [h.value_eq_zero has ha, if_neg]
      rintro ⟨z, hz, rfl⟩
      exact (hp z (ball_subset_closedBall hz)).1 has
    · have hd' := notMem_disc H has (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hoff : ι a ∈ P.off := (CurvePair.mem_off_iff (P := P)).2 fun b hb => by
        cases b
        exacts [ha (.inl ((h.piece.mem_lower a hd').1 hb)),
          ha (.inr ((h.piece.mem_upper a hd').1 hb))]
      rw [pieceDomain_of_notMem ha hd']
      rcases hd.zero_or_one _ hoff with h' | h'
      · rw [h', if_neg]
        rw [himg]
        exact fun hI => P.notMem_polygonSet hd.const hoff (by rw [h']; exact zero_ne_one)
          (interior_subset hI.2)
      · rw [h', if_pos]
        · rfl
        · rw [himg]
          exact ⟨h.piece.mem_source a hd', P.mem_interior_polygonSet hd.const hoff h'⟩
  · exact (h.piece.mem_lower _ (hd2 _ (hcp t))).1 (by
      rw [(hp _ (hcp t)).2.2]; exact hlower i hi t ht)
  · exact (h.piece.mem_upper _ (hd2 _ (hcp t))).1 (by
      rw [(hp _ (hcp t)).2.2]; exact hupper i hi t ht)
  · have hqc : a ∈ H.alphaSet ∩ H.betaSet := by
      rcases ha with ha | ha
      exacts [⟨(x₁.2.1 ha.1).1.1, (x₁.2.1 ha.1).2⟩, ⟨(y₁.2.1 ha.1).1.1, (y₁.2.1 ha.1).2⟩]
    refine hquarter a hqc ⟨ι a, h.piece.mem_crossing hqc⟩ ?_ rfl
    by_contra hnc
    have hiff := hd.mem_iff_of_not_isCorner h.defect hnc
    rw [show ((⟨ι a, h.piece.mem_crossing hqc⟩ : P.Crossing) : Y) = ι a from rfl,
      h.first_iff a hqc, h.second_iff a hqc] at hiff
    rcases ha with ha | ha
    exacts [ha.2 (hiff.1 ha.1), ha.2 (hiff.2 ha.1)]
  · rintro ⟨z, hz, rfl⟩
    have hqc : p z ∈ H.alphaSet ∩ H.betaSet := ⟨(x₁.2.1 ha.1).1.1, (x₁.2.1 ha.1).2⟩
    have hxz := (h.first_iff _ hqc).2 ha.1
    have hyz := (h.second_iff _ hqc).2 ha.2
    rw [(hp z hz).2.2] at hxz hyz
    rcases (hx _).1 hxz with ⟨i, hi, hei⟩ | hR'
    · rcases (hy _).1 hyz with ⟨j, hj, hej⟩ | hR'
      exacts [hparity i hi j hj (hei.symm.trans hej), hRe _ (hei ▸ hR')]
    · exact hR _ hR' (hd.image_closedBall ▸ mem_image_of_mem e hz)
  · rintro ⟨z, hz, he⟩
    exact (hp z hz).1 (he ▸ H.endChart_spec.1)

end MissingPolygon

end FloerTheory.BorderedPairing
