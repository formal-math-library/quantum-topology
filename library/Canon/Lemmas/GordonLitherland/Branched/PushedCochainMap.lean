/-
The push of a branched double cover out along the normals of the surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame
import Canon.Lemmas.GordonLitherland.Branched.LinkingCochain

/-!
# Pushing out along the normals

Over the neighbourhood of the surface the point of `ℝ³` under a point of the cover is moved
along the odd direction: away from the surface on the sheet `1`, and through the surface to
beyond the mirror point on the sheet `0`.  The result is continuous across the cut and at the
pushed surface, and it misses a loop of the surface off which the surface is deep enough.

## Main definitions

* `Knot.GordonLitherland.BranchFrame.overNhd`: the points over the neighbourhood of the surface.
* `Knot.GordonLitherland.BranchFrame.offset`: the distance to which points are pushed.
* `Knot.GordonLitherland.BranchFrame.pushPoint`, `Knot.GordonLitherland.BranchFrame.pushOut`:
  the push.

## Main results

* `Knot.GordonLitherland.BranchFrame.continuousOn_pushOut`.
* `Knot.GordonLitherland.BranchFrame.pushOut_notMem_loopCone`.
-/

open scoped Topology InnerProductSpace
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland

/-- A nearest-point retraction is one on every smaller neighbourhood. -/
theorem IsNearestRetraction.of_le {F : Set E3} {δ δ' : ℝ} {p : E3 → E3}
    (h : IsNearestRetraction F δ p) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsNearestRetraction F δ' p :=
  have hs : thickening δ' F ⊆ thickening δ F := thickening_mono hle F
  ⟨h0, h.continuousOn.mono hs, fun x hx => h.mem x (hs hx), fun x hx => h.dist_eq x (hs hx),
    fun x hx => h.inner_nonpos x (hs hx),
    fun x q hq hd => h.eq_of_inner_nonpos x q hq (hd.trans_le hle)⟩

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- The points over the neighbourhood of the surface. -/
def overNhd : Set E4 := {y | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} ∩ radialPoint ⁻¹' thickening D.δ F

/-- The points over the neighbourhood form an open set. -/
theorem isOpen_overNhd : IsOpen D.overNhd :=
  continuousOn_radialPoint.2.isOpen_inter_preimage continuousOn_radialPoint.1 isOpen_thickening

/-- The tube lies over the neighbourhood. -/
theorem tube_subset_overNhd (c : ℝ) : D.tube c ⊆ D.overNhd := fun _ hy =>
  ⟨⟨hy.1, hy.2.1⟩, hy.2.2.1⟩

/-- Off the side region a point of the ball over the neighbourhood is not above the push of its
foot. -/
theorem le_of_notMem_sideRegion {y : E4} (hy : y ∈ D.overNhd) (hy1 : ‖y‖ ≤ 1)
    (hs : y ∉ sideRegion F f D.δ D.p) : ‖y‖ ≤ 1 - f (D.p (radialPoint y)) :=
  not_lt.1 fun h => hs
    ⟨_, hy.2, h, hy1, hy.1.1, eq_smul_stereoInv_radialPoint hy.1.1 hy.1.2⟩

/-- The distance to which the point under `y` is pushed from its foot. -/
def offset (y : E4) : ℝ :=
  dist (radialPoint y) (D.p (radialPoint y)) +
    D.δ / 2 * (max 0 (1 - 2 * (dist (radialPoint y) (D.p (radialPoint y)) / D.δ)) *
      max 0 (‖y‖ - 1 + f (D.p (radialPoint y))))

/-- The offset is at least the distance to the foot. -/
theorem dist_le_offset (y : E4) :
    dist (radialPoint y) (D.p (radialPoint y)) ≤ D.offset y :=
  le_add_of_nonneg_right (mul_nonneg (half_pos D.retraction.pos).le
    (mul_nonneg (le_max_left _ _) (le_max_left _ _)))

/-- The offset is nonnegative. -/
theorem offset_nonneg (y : E4) : 0 ≤ D.offset y := dist_nonneg.trans (D.dist_le_offset y)

/-- Where the point is not above the push of its foot the offset is the distance to the foot. -/
theorem offset_eq_dist_of_le {y : E4} (h : ‖y‖ ≤ 1 - f (D.p (radialPoint y))) :
    D.offset y = dist (radialPoint y) (D.p (radialPoint y)) := by
  rw [offset, max_eq_left (show ‖y‖ - 1 + f (D.p (radialPoint y)) ≤ 0 by linarith), mul_zero,
    mul_zero, add_zero]

/-- At half the radius or more the offset is the distance to the foot. -/
theorem offset_eq_dist_of_half_le {y : E4}
    (h : D.δ / 2 ≤ dist (radialPoint y) (D.p (radialPoint y))) :
    D.offset y = dist (radialPoint y) (D.p (radialPoint y)) := by
  have h1 : (1 : ℝ) ≤ 2 * (dist (radialPoint y) (D.p (radialPoint y)) / D.δ) := by
    rw [← mul_div_assoc, le_div_iff₀ D.retraction.pos]
    linarith
  rw [offset, max_eq_left (sub_nonpos.2 h1), zero_mul, mul_zero, add_zero]

/-- In the ball over the neighbourhood the offset is less than twice the radius. -/
theorem offset_lt {y : E4} (hy : y ∈ D.overNhd) (hy1 : ‖y‖ ≤ 1) : D.offset y < 2 * D.δ := by
  have hδ := D.retraction.pos
  have hd := D.retraction.dist_lt hy.2
  obtain ⟨hf0, hf1⟩ := D.depth.mem_Ico (D.retraction.mem _ hy.2)
  have h : max 0 (1 - 2 * (dist (radialPoint y) (D.p (radialPoint y)) / D.δ)) *
      max 0 (‖y‖ - 1 + f (D.p (radialPoint y))) ≤ 1 := by
    refine mul_le_one₀ (max_le zero_le_one (sub_le_self _ ?_)) (le_max_left _ _)
      (max_le zero_le_one (by linarith))
    exact mul_nonneg zero_le_two (div_nonneg dist_nonneg hδ.le)
  have := mul_le_mul_of_nonneg_left h (half_pos hδ).le
  rw [offset]
  linarith

/-- In the side region the offset is positive. -/
theorem offset_pos {y : E4} (hy : y ∈ sideRegion F f D.δ D.p) : 0 < D.offset y := by
  obtain ⟨-, h1, -⟩ := radialPoint_of_mem_sideRegion hy
  rcases (dist_nonneg (x := radialPoint y) (y := D.p (radialPoint y))).eq_or_lt with h | h
  · rw [offset, ← h]
    simp only [zero_div, mul_zero, sub_zero, max_eq_right zero_le_one, one_mul, zero_add]
    refine mul_pos (half_pos D.retraction.pos) ?_
    rw [max_eq_right (by linarith)]
    linarith
  · exact h.trans_le (D.dist_le_offset y)

/-- The offset is continuous over the neighbourhood. -/
theorem continuousOn_offset : ContinuousOn D.offset D.overNhd := by
  have hX : ContinuousOn radialPoint D.overNhd :=
    continuousOn_radialPoint.2.mono inter_subset_left
  have hP : ContinuousOn (fun y => D.p (radialPoint y)) D.overNhd :=
    D.retraction.continuousOn.comp hX fun y hy => hy.2
  have hd : ContinuousOn (fun y => dist (radialPoint y) (D.p (radialPoint y))) D.overNhd :=
    continuous_dist.comp_continuousOn (hX.prodMk hP)
  exact hd.add (continuousOn_const.mul ((continuousOn_const.sup (continuousOn_const.sub
    (continuousOn_const.mul (hd.div_const _)))).mul (continuousOn_const.sup
      ((continuous_norm.continuousOn.sub continuousOn_const).add
        (D.depth.continuous.comp_continuousOn hP)))))

/-- The point under a pushed point: on the side region by the odd direction, elsewhere the
point itself on the sheet `1` and at the pushed surface, its mirror point on the sheet `0`. -/
def pushPoint (q : M) : E3 :=
  open scoped Classical in
  if π q ∈ sideRegion F f D.δ D.p then
    D.p (radialPoint (π q)) - D.offset (π q) • D.e q
  else if q ∈ D.sheetSet 0 then
    D.p (radialPoint (π q)) - (radialPoint (π q) - D.p (radialPoint (π q)))
  else radialPoint (π q)

/-- The push of the cover into `ℝ⁴`, at the same radius. -/
def pushOut (q : M) : E4 :=
  open scoped Classical in
  if π q ∈ D.overNhd then ‖π q‖ • (stereoInv (D.pushPoint q) : E4) else π q

/-- The pushed point is no further from the foot than the offset. -/
theorem norm_pushPoint_sub_le (q : M) :
    ‖D.pushPoint q - D.p (radialPoint (π q))‖ ≤ D.offset (π q) := by
  have h := D.dist_le_offset (π q)
  rw [pushPoint]
  split_ifs with h1 h2
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, D.odd.norm_eq q h1, mul_one,
      Real.norm_of_nonneg (D.offset_nonneg _)]
  · rwa [sub_sub_cancel_left, norm_neg, ← dist_eq_norm]
  · rwa [← dist_eq_norm]

/-- On the sheet `i` the odd direction times the distance to the foot is the signed
displacement. -/
theorem dist_smul_e {q : M} {i : Fin 2} (hi : q ∈ D.sheetSet i)
    (hs : π q ∈ sideRegion F f D.δ D.p) :
    dist (radialPoint (π q)) (D.p (radialPoint (π q))) • D.e q =
      (-1 : ℝ) ^ (i : ℕ) • (radialPoint (π q) - D.p (radialPoint (π q))) := by
  have he : D.e q = (-1 : ℝ) ^ (i : ℕ) • unitDisplacement D.p (π q) := by
    conv_lhs => rw [hi.2]
    exact D.odd.eq_smul i _ ⟨hi.1, hs⟩
  rw [he, smul_comm, unitDisplacement, dist_eq_norm]
  rcases eq_or_ne (radialPoint (π q) - D.p (radialPoint (π q))) 0 with h | h
  · rw [h, norm_zero, zero_smul]
  · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

/-- On the sheet `i` the pushed point is near the point or its mirror point. -/
theorem norm_pushPoint_sub_sheet_le {q : M} {i : Fin 2} (hi : q ∈ D.sheetSet i) :
    ‖D.pushPoint q - (D.p (radialPoint (π q)) -
        (-1 : ℝ) ^ (i : ℕ) • (radialPoint (π q) - D.p (radialPoint (π q))))‖ ≤
      D.offset (π q) - dist (radialPoint (π q)) (D.p (radialPoint (π q))) := by
  have h0 : 0 ≤ D.offset (π q) - dist (radialPoint (π q)) (D.p (radialPoint (π q))) :=
    sub_nonneg.2 (D.dist_le_offset _)
  rw [pushPoint]
  split_ifs with h1 h2
  · rw [sub_sub_sub_cancel_left, ← D.dist_smul_e hi h1, ← sub_smul, norm_smul,
      D.odd.norm_eq q h1, mul_one, norm_sub_rev, Real.norm_of_nonneg h0]
  · obtain rfl : i = 0 := D.sheets.index_eq hi.1 (hi.2.symm.trans h2.2)
    simpa using h0
  · obtain rfl : i = 1 := by
      fin_cases i
      exacts [absurd hi h2, rfl]
    simpa using h0

/-- **The push is continuous** off the centre, over the neighbourhood of the surface and on the
sheet `1`. -/
theorem continuousOn_pushOut [T2Space M] :
    ContinuousOn D.pushOut {q | π q ≠ 0 ∧ (π q ∈ D.overNhd ∨ q ∈ D.sheetSet 1)} := by
  have hπ := D.cover.continuous
  have hball : ∀ q, ‖π q‖ ≤ 1 := fun q => mem_closedBall_zero_iff.1 (D.cover.mem_closedBall q)
  rintro q₀ ⟨h0, hq₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hT : π q₀ ∈ D.overNhd
  · -- over the neighbourhood
    have hTn : π ⁻¹' D.overNhd ∈ 𝓝 q₀ := (D.isOpen_overNhd.preimage hπ).mem_nhds hT
    suffices hW : ContinuousAt D.pushPoint q₀ by
      refine ((hπ.norm.continuousAt).smul ((continuous_subtype_val.comp
        continuous_stereoInv).continuousAt.comp hW)).congr ?_
      filter_upwards [hTn] with q hq
      rw [pushOut, if_pos (show π q ∈ D.overNhd from hq)]
      rfl
    have hX : ContinuousAt (fun q => radialPoint (π q)) q₀ :=
      (((continuousOn_radialPoint.2.mono inter_subset_left).continuousAt
        (D.isOpen_overNhd.mem_nhds hT)).comp hπ.continuousAt)
    have hP : ContinuousAt (fun q => D.p (radialPoint (π q))) q₀ :=
      (D.retraction.continuousOn.continuousAt (isOpen_thickening.mem_nhds hT.2)).comp
        (f := fun q => radialPoint (π q)) hX
    have hL : ContinuousAt (fun q => D.offset (π q)) q₀ :=
      (D.continuousOn_offset.continuousAt (D.isOpen_overNhd.mem_nhds hT)).comp hπ.continuousAt
    by_cases hs : π q₀ ∈ sideRegion F f D.δ D.p
    · obtain ⟨O, hO, hOeq⟩ := D.retraction.exists_isOpen_sideRegion D.depth
      have hn : π ⁻¹' sideRegion F f D.δ D.p ∈ 𝓝 q₀ :=
        mem_of_superset ((hO.preimage hπ).mem_nhds (hOeq ▸ hs : π q₀ ∈ O ∩ _).1) fun q hq => by
          rw [mem_preimage, hOeq]
          exact ⟨hq, D.cover.mem_closedBall q⟩
      refine (hP.sub (hL.smul (D.odd.continuousOn.continuousAt hn))).congr ?_
      filter_upwards [hn] with q hq
      rw [pushPoint, if_pos (show π q ∈ sideRegion F f D.δ D.p from hq)]
      rfl
    have hle := D.le_of_notMem_sideRegion hT (hball q₀) hs
    have hL0 := D.offset_eq_dist_of_le hle
    by_cases hc : π q₀ ∈ cutSet F f
    · -- at the pushed surface
      have hb : π q₀ ∈ branchSet F f := by
        by_contra hb
        exact hs (D.retraction.cutSet_diff_subset D.depth ⟨hc, hb⟩)
      have hF : radialPoint (π q₀) ∈ F := by
        obtain ⟨x, hx, he⟩ := hb
        rw [← he, radialPoint_smul (D.depth.pos_of_le hx le_rfl)]
        exact hx
      have hd0 : D.offset (π q₀) = 0 := by
        rw [hL0, D.retraction.apply_self hF, dist_self]
      have hval : D.pushPoint q₀ = D.p (radialPoint (π q₀)) := by
        refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
        rw [← hd0]
        exact D.norm_pushPoint_sub_le q₀
      rw [ContinuousAt, hval]
      have hlim : Tendsto (fun q => D.pushPoint q - D.p (radialPoint (π q))) (𝓝 q₀) (𝓝 0) :=
        squeeze_zero_norm (fun q => D.norm_pushPoint_sub_le q) (hd0 ▸ hL.tendsto)
      simpa using hlim.add hP.tendsto
    · -- on an open sheet
      obtain ⟨i, hi⟩ := D.sheets.exists_eq q₀ ⟨D.cover.mem_closedBall q₀, hc⟩
      have hin : D.sheetSet i ∈ 𝓝 q₀ :=
        (D.isOpen_sheetSet i).mem_nhds ⟨⟨D.cover.mem_closedBall q₀, hc⟩, hi⟩
      set B := fun q => D.p (radialPoint (π q)) -
        (-1 : ℝ) ^ (i : ℕ) • (radialPoint (π q) - D.p (radialPoint (π q))) with hBdef
      have hB : ContinuousAt B q₀ := hP.sub ((hX.sub hP).const_smul ((-1 : ℝ) ^ (i : ℕ)))
      have hval : D.pushPoint q₀ = B q₀ := by
        refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
        exact (D.norm_pushPoint_sub_sheet_le
          ⟨⟨D.cover.mem_closedBall q₀, hc⟩, hi⟩).trans (by rw [hL0, sub_self])
      have hd : ContinuousAt (fun q => dist (radialPoint (π q)) (D.p (radialPoint (π q)))) q₀ :=
        hX.dist hP
      have hlim : Tendsto (fun q => D.pushPoint q - B q) (𝓝 q₀) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun q => D.offset (π q) -
          dist (radialPoint (π q)) (D.p (radialPoint (π q)))) (𝓝 q₀) (𝓝 0))
        · filter_upwards [hin] with q hq using D.norm_pushPoint_sub_sheet_le hq
        · simpa [hL0] using hL.tendsto.sub hd.tendsto
      rw [ContinuousAt, hval]
      simpa using hlim.add hB.tendsto
  · -- away from the surface on the sheet `1`
    have h1 := hq₀.resolve_left hT
    set K : Set E4 := (fun a : ℝ × E3 => a.1 • (stereoInv a.2 : E4)) ''
      (Icc 0 1 ×ˢ cthickening (D.δ / 2) F)
    have hK : IsCompact K := (isCompact_Icc.prod D.isCompact.cthickening).image
      (continuous_fst.smul
        (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_snd)))
    have hK0 : π q₀ ∉ K := by
      rintro ⟨⟨ρ, x⟩, ⟨hρ, hx⟩, he⟩
      simp only at he hρ hx
      have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun e => h0 (by rw [← he, ← e, zero_smul])
      refine hT ⟨⟨norm_pos_iff.2 h0, ?_⟩, ?_⟩
      · rw [← he]
        exact apply_three_smul_stereoInv_ne hρ0 x
      · rw [mem_preimage, ← he, radialPoint_smul hρ0]
        exact cthickening_subset_thickening' D.retraction.pos
          (half_lt_self D.retraction.pos) F hx
    refine hπ.continuousAt.congr ?_
    filter_upwards [(D.isOpen_sheetSet 1).mem_nhds h1,
      (hK.isClosed.isOpen_compl.preimage hπ).mem_nhds hK0] with q hq hqK
    rw [pushOut]
    split_ifs with hqT
    swap
    · rfl
    have hd : D.δ / 2 ≤ dist (radialPoint (π q)) (D.p (radialPoint (π q))) := by
      by_contra hlt
      refine hqK ⟨(‖π q‖, radialPoint (π q)), ⟨⟨norm_nonneg _, hball q⟩, ?_⟩,
        (eq_smul_stereoInv_radialPoint hqT.1.1 hqT.1.2).symm⟩
      exact mem_cthickening_of_dist_le _ _ _ _ (D.retraction.mem _ hqT.2) (not_le.1 hlt).le
    have hW : D.pushPoint q = radialPoint (π q) := by
      refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
      simpa [D.offset_eq_dist_of_half_le hd] using D.norm_pushPoint_sub_sheet_le hq
    rw [hW]
    exact eq_smul_stereoInv_radialPoint hqT.1.1 hqT.1.2

/-- A point at a positive distance less than twice the radius from the foot along the odd
direction is off the surface. -/
theorem sub_smul_e_notMem (hr : IsNearestRetraction F (2 * D.δ) D.p) {q : M}
    (hs : π q ∈ sideRegion F f D.δ D.p) {a : ℝ} (ha : 0 < a) (ha2 : a < 2 * D.δ) :
    D.p (radialPoint (π q)) - a • D.e q ∉ F := by
  have hP : D.p (radialPoint (π q)) ∈ F :=
    D.retraction.mem _ (radialPoint_of_mem_sideRegion hs).1
  intro hw
  have h1 : D.p (D.p (radialPoint (π q)) - a • D.e q) = D.p (radialPoint (π q)) := by
    refine hr.eq_of_inner_nonpos _ _ hP ?_ fun w hw' => ?_
    · rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, D.odd.norm_eq q hs, mul_one,
        Real.norm_of_nonneg ha.le]
    · rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, D.odd.inner_eq q hs w hw',
        mul_zero, neg_zero]
  rw [D.retraction.apply_self hw, sub_eq_self, smul_eq_zero] at h1
  have := D.odd.norm_eq q hs
  simp [h1.resolve_left ha.ne'] at this

/-- **The push misses the loop**, if the points of the surface of depth at most `η` are far from
it. -/
theorem pushOut_notMem_loopCone (hr : IsNearestRetraction F (2 * D.δ) D.p) {b : ℝ → E3}
    (hbF : ∀ t, b t ∈ F) {η : ℝ} (hb : ∀ t, ∀ x ∈ F, f x ≤ η → 2 * D.δ ≤ dist (b t) x) {q : M}
    (h0 : π q ≠ 0) (hq : 1 - η < ‖π q‖) : D.pushOut q ∉ loopCone b := by
  have hpos : 0 < ‖π q‖ := norm_pos_iff.2 h0
  rw [pushOut]
  split_ifs with hT
  · rw [smul_stereoInv_mem_loopCone_iff hpos]
    rintro ⟨t, ht⟩
    have h1 : ‖π q‖ ≤ 1 := mem_closedBall_zero_iff.1 (D.cover.mem_closedBall q)
    by_cases hs : π q ∈ sideRegion F f D.δ D.p
    · rw [pushPoint, if_pos hs] at ht
      exact D.sub_smul_e_notMem hr hs (D.offset_pos hs) (D.offset_lt hT h1) (ht ▸ hbF t)
    · have hle := D.le_of_notMem_sideRegion hT h1 hs
      have h2 := hb t _ (D.retraction.mem _ hT.2) (by linarith)
      rw [dist_eq_norm, ht] at h2
      linarith [D.norm_pushPoint_sub_le q, D.offset_eq_dist_of_le hle,
        D.retraction.dist_lt hT.2, D.retraction.pos]
  · intro hc
    obtain ⟨ρ, t, hρ, he⟩ := hc
    have hρ' : 0 < ρ := hρ.lt_of_ne fun e => h0 (by rw [he, ← e, zero_smul])
    refine hT ⟨⟨hpos, ?_⟩, ?_⟩
    · rw [he]
      exact apply_three_smul_stereoInv_ne hρ' _
    · rw [mem_preimage, he, radialPoint_smul hρ']
      exact self_subset_thickening D.retraction.pos F (hbF t)

end BranchFrame

end Knot.GordonLitherland
