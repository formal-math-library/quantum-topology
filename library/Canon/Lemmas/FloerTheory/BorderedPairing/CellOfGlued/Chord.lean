/-
A polygon in a surface that contains a bordered diagram, near the sectors of one chord.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Band
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceDomain
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors
import Canon.Lemmas.FloerAnalysis.NICE.PolygonSides

/-!
# A polygon near a chord

Let a surface contain a bordered diagram outside the disc of radius `1/2` at the puncture, and
let a function on its regions read the profile of one chord in the sectors.  In the annulus
between the radii `1/2` and one the closure of its regions of value one is the closed band of the
chord, and its interior the open one.

## Main results

* `FloerTheory.BorderedPairing.ChordAt.mem_polygonSet_iff`: the closed band.
* `FloerTheory.BorderedPairing.ChordAt.mem_interior_iff`: the open band.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
  FloerAnalysis.Cells

noncomputable section

namespace FloerTheory.BorderedPairing

open CutBand

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The direction in the middle between the ends of a chord. -/
def chordMid (c : Fin (4 * k) × Fin (4 * k)) : ℝ := (H.angle c.1 + H.angle c.2) / 2

/-- Half the angle between the ends of a chord. -/
def chordHalf (c : Fin (4 * k) × Fin (4 * k)) : ℝ := (H.angle c.1 - H.angle c.2) / 2

/-- Every number has an angle in the turn `[-2π, 0]`. -/
theorem exists_turn_angle (z : ℂ) :
    ∃ θ ∈ Icc (-(2 * π)) 0, z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rcases le_or_gt (Complex.arg z) 0 with h | h
  · exact ⟨_, ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], h⟩,
      (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  · refine ⟨Complex.arg z - 2 * π, ⟨by linarith, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩,
      ?_⟩
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, show ((2 * π : ℝ) : ℂ) = 2 * π by
      push_cast; rfl, Complex.exp_two_pi_mul_I, div_one, Complex.norm_mul_exp_arg_mul_I]

/-- The point of a ray of the chart is on the α-curves. -/
theorem ray_mem_alphaSet {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (q : Fin (4 * k)) :
    H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)) ∈ H.alphaSet := by
  have hn : ‖(r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
  refine .inr (mem_iUnion.2 ⟨Z.matching q, (H.arc_rays _ _
    (mem_ball_zero_iff.2 (hn.trans_lt hr.2))).2 (.inr ⟨q, rfl, ?_⟩)⟩)
  rw [hn]

/-- A chart point is off the β-circles. -/
theorem symm_notMem_betaSet {z : ℂ} (hz : ‖z‖ < 1) : H.endChart.symm z ∉ H.betaSet := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (H.circle_spec.1 j).2 hj
    (H.endChart.map_target (mem_endChart_target H hz))

/-- A point of the chart is in the open disc of a radius exactly when its coordinate is. -/
theorem symm_mem_ball_iff {z : ℂ} (hz : ‖z‖ < 1) {ρ : ℝ} (hρ : ρ ≤ 1) :
    H.endChart.symm z ∈ H.endChart.symm '' ball 0 ρ ↔ ‖z‖ < ρ := by
  refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩⟩
  rw [← H.endChart.symm.injOn (mem_endChart_target H ((mem_ball_zero_iff.1 hw).trans_le hρ))
    (mem_endChart_target H hz) he]
  exact mem_ball_zero_iff.1 hw

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}

/-- The function `f` on the regions of a surface that contains the diagram outside the disc reads
the profile of the chord `c` in the sectors. -/
structure ChordAt (ι : OpenPartialHomeomorph H.Surface Y) (P : CurvePair Y d) (f : Y → ℤ)
    (c : Fin (4 * k) × Fin (4 * k)) : Prop where
  /-- The diagram is a piece. -/
  piece : IsPieceOf H ι (P.union false) (P.union true)
  /-- The function is constant on regions. -/
  const : P.IsRegionConstant f
  /-- The chord runs up. -/
  lt : c.1 < c.2
  /-- The sectors. -/
  profile : ∀ j, pieceDomain H ι f (H.sectorPoint j) = sectorProfile [{c}] j

variable {H} {c : Fin (4 * k) × Fin (4 * k)}

/-- The ends of a chord span an angle between zero and a turn. -/
theorem chord_bounds (hc : c.1 < c.2) :
    0 < chordHalf H c ∧ chordHalf H c < π ∧ -(2 * π) < chordMid H c - chordHalf H c ∧
      chordMid H c + chordHalf H c < 0 := by
  have h := H.angle_spec.1 hc
  have h1 := H.angle_spec.2 c.1
  have h2 := H.angle_spec.2 c.2
  simp only [chordMid, chordHalf, mem_Ioo] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The lower end of the band of a chord. -/
theorem chord_lo : chordMid H c - chordHalf H c = H.angle c.2 := by
  simp only [chordMid, chordHalf]; ring

/-- The upper end of the band of a chord. -/
theorem chord_hi : chordMid H c + chordHalf H c = H.angle c.1 := by
  simp only [chordMid, chordHalf]; ring

/-- The points of the two edges of the band are on the α-curves. -/
theorem edge_mem_alphaSet {z : ℂ} (hz : ‖z‖ < 1)
    (he : |offset (chordMid H c) z| = chordHalf H c) : H.endChart.symm z ∈ H.alphaSet := by
  rw [← polar_offset (m := chordMid H c) z, polar]
  rcases eq_or_eq_neg_of_abs_eq he with h | h <;> rw [h]
  · rw [chord_hi]
    exact ray_mem_alphaSet H ⟨norm_nonneg z, hz⟩ _
  · rw [← sub_eq_add_neg, chord_lo]
    exact ray_mem_alphaSet H ⟨norm_nonneg z, hz⟩ _

variable {ι : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {f : Y → ℤ}

omit [RiemannSurface Y] in
/-- The values of a piece in the chart are those of the sectors of the chord. -/
theorem ChordAt.value (h : ChordAt H ι P f c) {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1)
    (hz : H.endChart.symm z ∉ H.alphaSet) :
    (pieceDomain H ι f (H.endChart.symm z) = 1 ↔ |offset (chordMid H c) z| < chordHalf H c) ∧
      (pieceDomain H ι f (H.endChart.symm z) = 0 ↔
        ¬ |offset (chordMid H c) z| ≤ chordHalf H c) := by
  obtain ⟨hc0, hcπ, hlo, hhi⟩ := chord_bounds (H := H) h.lt
  obtain ⟨θ, hθ, he⟩ := exists_turn_angle z
  obtain ⟨j, hj⟩ := exists_inSector H.angle_spec.1 hθ fun q hq => hz (by
    rw [he, hq]; exact ray_mem_alphaSet H ⟨h0.le, h1⟩ q)
  have hv := (apply_inSector H (h.piece.pieceDomain_eq_on_regions h.const) ⟨h0, h1⟩ hj).2
  rw [← he, h.profile, sectorProfile_singleton] at hv
  have hiff : θ ∈ Ioo (H.angle c.2) (H.angle c.1) ↔ ((c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2) :=
    ⟨fun h' => ⟨not_le.1 fun hle => h'.2.not_gt ((hj.2 _).2 hle),
      not_lt.1 fun hlt => h'.1.not_gt ((hj.2 _).1 hlt)⟩,
      fun h' => ⟨(hj.2 _).2 h'.2, (hj.2 _).1 h'.1⟩⟩
  have hcl : θ ∈ Icc (H.angle c.2) (H.angle c.1) ↔ θ ∈ Ioo (H.angle c.2) (H.angle c.1) := by
    refine ⟨fun h' => ⟨lt_of_le_of_ne h'.1 fun h'' => hz ?_, lt_of_le_of_ne h'.2 fun h'' => hz ?_⟩,
      fun h' => Ioo_subset_Icc_self h'⟩
    · rw [he, ← h'']; exact ray_mem_alphaSet H ⟨h0.le, h1⟩ _
    · rw [he, h'']; exact ray_mem_alphaSet H ⟨h0.le, h1⟩ _
  have e1 := abs_offset_lt_iff (m := chordMid H c) (h := chordHalf H c) h0 hθ hlo hhi
  have e2 := abs_offset_le_iff (m := chordMid H c) (h := chordHalf H c) h0 hθ hlo hhi
  rw [← he, chord_lo, chord_hi] at e1 e2
  rw [hv, e1, e2, hcl, hiff]
  split_ifs with h' <;> simp [h']

namespace ChordAt

variable (h : ChordAt H ι P f c)
include h

omit [RiemannSurface Y] in
/-- The part of an open set of the annulus is open in the surface. -/
theorem isOpen_image {O : Set ℂ} (hO : IsOpen O) (hO' : ∀ z ∈ O, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1) :
    IsOpen (ι '' (H.endChart.symm '' O)) := by
  refine ι.isOpen_image_of_subset_source (H.endChart.isOpen_image_symm_of_subset_target hO
    fun z hz => mem_endChart_target H (hO' z hz).2) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h.piece.mem_source _ fun h' =>
    ((symm_mem_ball_iff H (hO' z hz).2 (by norm_num)).1 h').not_gt (hO' z hz).1

omit [RiemannSurface Y] in
/-- A point of the annulus off the curves of the surface is off those of the diagram, with the
same value. -/
theorem of_mem_off {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1)
    (hoff : ι (H.endChart.symm z) ∈ P.off) :
    H.endChart.symm z ∉ H.alphaSet ∧
      pieceDomain H ι f (H.endChart.symm z) = f (ι (H.endChart.symm z)) := by
  have hd : H.endChart.symm z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h' =>
    ((symm_mem_ball_iff H hz.2 (by norm_num)).1 h').not_gt hz.1
  have h' : H.endChart.symm z ∉ H.alphaSet ∪ H.betaSet := by
    rintro (h' | h')
    · exact (CurvePair.mem_off_iff (P := P)).1 hoff false ((h.piece.mem_lower _ hd).2 h')
    · exact (CurvePair.mem_off_iff (P := P)).1 hoff true ((h.piece.mem_upper _ hd).2 h')
  exact ⟨fun h'' => h' (.inl h''), pieceDomain_of_notMem h' hd⟩

/-- The open band is inside the polygon. -/
theorem mem_interior_of_lt {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1)
    (ho : |offset (chordMid H c) z| < chordHalf H c) :
    ι (H.endChart.symm z) ∈ interior (P.polygonSet f) := by
  obtain ⟨hc0, hcπ, -, -⟩ := chord_bounds (H := H) h.lt
  refine P.mem_interior_of_forall (h.isOpen_image (isOpen_openBand (m := chordMid H c)
    (h := chordHalf H c) (a := 1 / 2) (b := 1) (by norm_num) hcπ) fun w hw => hw.1) ?_
    ⟨_, ⟨z, ⟨hz, ho⟩, rfl⟩, rfl⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hoff
  obtain ⟨ha, hv⟩ := h.of_mem_off hw.1 hoff
  rw [← hv]
  exact (h.value (by linarith [hw.1.1]) hw.1.2 ha).1.2 hw.2

omit [RiemannSurface Y] in
/-- Outside the closed band the surface is outside the polygon. -/
theorem notMem_of_not_le {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1)
    (ho : ¬ |offset (chordMid H c) z| ≤ chordHalf H c) :
    ι (H.endChart.symm z) ∉ P.polygonSet f := by
  obtain ⟨hc0, hcπ, -, -⟩ := chord_bounds (H := H) h.lt
  have hO : IsOpen ({w : ℂ | ‖w‖ ∈ Ioo (1 / 2 : ℝ) 1} \
      band (chordMid H c) (chordHalf H c) (1 / 4) 1) :=
    (isOpen_Ioo.preimage continuous_norm).sdiff (isCompact_band (by norm_num) hcπ).isClosed
  refine P.notMem_of_forall (h.isOpen_image hO fun w hw => hw.1) ?_
    ⟨_, ⟨z, ⟨hz, fun h' => ho h'.2⟩, rfl⟩, rfl⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hoff
  obtain ⟨ha, hv⟩ := h.of_mem_off hw.1 hoff
  rw [← hv, (h.value (by linarith [hw.1.1]) hw.1.2 ha).2.2 fun h' =>
    hw.2 ⟨⟨by linarith [hw.1.1], hw.1.2.le⟩, h'⟩]
  exact zero_ne_one

/-- **The closed band** is the part of the polygon in the annulus. -/
theorem mem_polygonSet_iff {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1) :
    ι (H.endChart.symm z) ∈ P.polygonSet f ↔
      |offset (chordMid H c) z| ≤ chordHalf H c := by
  refine ⟨fun hK => by_contra fun ho => h.notMem_of_not_le hz ho hK, fun ho => ?_⟩
  obtain ⟨hc0, hcπ, -, -⟩ := chord_bounds (H := H) h.lt
  obtain ⟨a, ha, haz⟩ := exists_between hz.1
  obtain ⟨b, hzb, hb⟩ := exists_between hz.2
  have hcl := band_subset_closure_openBand (m := chordMid H c) (by linarith : 0 < a)
    (haz.trans hzb) hc0 hcπ ⟨⟨haz.le, hzb.le⟩, ho⟩
  have hd : H.endChart.symm z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h' =>
    ((symm_mem_ball_iff H hz.2 (by norm_num)).1 h').not_gt hz.1
  have hcont : ContinuousAt (fun w => ι (H.endChart.symm w)) z :=
    ContinuousAt.comp (g := ι) (ι.continuousAt (h.piece.mem_source _ hd))
      (H.endChart.continuousAt_symm (mem_endChart_target H hz.2))
  refine isClosed_closure.closure_subset_iff.2 ?_ (hcont.continuousWithinAt.mem_closure_image hcl)
  rintro _ ⟨w, hw, rfl⟩
  exact interior_subset (h.mem_interior_of_lt ⟨ha.trans hw.1.1, hw.1.2.trans hb⟩ hw.2)

/-- **The open band** is the part of its interior there. -/
theorem mem_interior_iff {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 1) :
    ι (H.endChart.symm z) ∈ interior (P.polygonSet f) ↔
      |offset (chordMid H c) z| < chordHalf H c := by
  refine ⟨fun hI => ?_, h.mem_interior_of_lt hz⟩
  obtain ⟨hc0, hcπ, hlo, hhi⟩ := chord_bounds (H := H) h.lt
  set m := chordMid H c
  set t := chordHalf H c
  refine lt_of_le_of_ne ((h.mem_polygonSet_iff hz).1 (interior_subset hI)) fun he => ?_
  have hd : H.endChart.symm z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h' =>
    ((symm_mem_ball_iff H hz.2 (by norm_num)).1 h').not_gt hz.1
  -- turning away from the edge leaves the polygon
  set σ : ℝ := if offset m z = t then 1 else -1
  set g : ℝ → ℂ := fun s => polar m (‖z‖, offset m z + σ * s)
  have hg0 : g 0 = z := by simp [g, polar_offset]
  have hgc : Continuous g := continuous_polar.comp (by fun_prop)
  have hcont : ContinuousAt (fun s => ι (H.endChart.symm (g s))) 0 := by
    refine ContinuousAt.comp (g := ι) ?_ (ContinuousAt.comp (g := H.endChart.symm) ?_
      hgc.continuousAt)
    · rw [hg0]; exact ι.continuousAt (h.piece.mem_source _ hd)
    · rw [hg0]; exact H.endChart.continuousAt_symm (mem_endChart_target H hz.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hI)))
  set s := min (ε / 2) ((π - t) / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsπ : s < π - t := (min_le_right _ _).trans_lt (by linarith)
  have hIs := interior_subset (hball (show s ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact (min_le_left _ _).trans_lt (by linarith)))
  have hgn : ‖g s‖ = ‖z‖ := norm_polar (p := (‖z‖, offset m z + σ * s)) (norm_nonneg z)
  have hz0 : 0 < ‖z‖ := by linarith [hz.1]
  have hle := (h.mem_polygonSet_iff (hgn.symm ▸ hz)).1 hIs
  change |offset m (g s)| ≤ t at hle
  rcases eq_or_eq_neg_of_abs_eq he with he' | he'
  · have : g s = polar m (‖z‖, t + s) := by simp [g, σ, he']
    rw [this, offset_polar (p := (‖z‖, t + s)) hz0 ⟨by linarith, by linarith⟩] at hle
    linarith [(abs_le.1 hle).2]
  · have : g s = polar m (‖z‖, -t - s) := by
      simp [g, σ, he', show ¬ -t = t by linarith, sub_eq_add_neg]
    rw [this, offset_polar (p := (‖z‖, -t - s)) hz0 ⟨by linarith, by linarith⟩] at hle
    linarith [(abs_le.1 hle).1]

end ChordAt

end FloerTheory.BorderedPairing
