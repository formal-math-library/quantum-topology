/-
Closing a family of arcs around the annulus.
-/
import Canon.Lemmas.Knot.TangleClosure.BlendHeight
import Canon.Lemmas.Knot.TangleClosure.Margins
import Canon.Lemmas.Knot.TangleClosure.StrandFamily
import Mathlib.Algebra.Order.Round

/-!
# The closing of a family of arcs

Let the member at time `0` of a family of arcs have matched ends, glued smoothly.  Near the ends
of an arc the time runs back to `0`, so that the traces of the moving ends are connecting strands,
and the height is made linear there.  The result is a strand family which begins with the closed
member at time `0` and is monotone at time `1` if the member there is.

## Main results

* `Knot.ClosingData.exists_strandFamily`: the strand family.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The projections to the disc of the two halves of a closed strand near a seam. -/
def seamCurve (α : ArcFamily n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : ℝ) : ℂ :=
  if 0 ≤ x then (α.arc 0 (σ i) x).1 else (α.arc 0 i (1 + x)).1

/-- A family of arcs with linear ends at time `0`, glued smoothly there, and margins. -/
structure ClosingData (n : ℕ) where
  /-- The family. -/
  family : ArcFamily n
  /-- The slope of the ends at time `0`. -/
  slope : ℝ
  /-- The width of the linear ends at time `0`. -/
  zone : ℝ
  /-- The width of the connecting strands. -/
  eps : ℝ
  /-- The width of the zones of positive slope. -/
  zeta : ℝ
  /-- The least slope in these zones. -/
  mu : ℝ
  /-- The distance of the heights beyond the zones from the ends. -/
  nu : ℝ
  linear : family.HasLinearEnds slope zone
  margins : family.Margins zone eps zeta mu nu
  /-- The arc that continues an arc at time `0`. -/
  next : Equiv.Perm (Fin n)
  feet : ∀ i, (family.arc 0 i 1).1 = (family.arc 0 (next i) 0).1
  seam : ∀ i, ContDiffAt ℝ ∞ (seamCurve family next i) 0

namespace ClosingData

variable (D : ClosingData n)

/-- The time of the family away from the seams. -/
def mainTime (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1)

/-- The slope of the connecting strands. -/
def lineSlope (u : ℝ) : ℝ :=
  D.slope + (min D.slope D.mu - D.slope) * Real.smoothTransition (2 * u)

/-- The time at a parameter: it runs back to `0` at the seams. -/
def time (u s : ℝ) : ℝ :=
  mainTime u * (1 - cutoff D.eps (2 * D.eps) s) * (1 - cutoff D.eps (2 * D.eps) (1 - s))

/-- One period of a closed strand. -/
def block (u : ℝ) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  ((D.family.arc (D.time u s) i s).1,
    blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) i x).2) s)

/-- A closed strand. -/
def curve (u : ℝ) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  ((D.block u ((D.next ^ ⌊s⌋) i) (Int.fract s)).1,
    (D.block u ((D.next ^ ⌊s⌋) i) (Int.fract s)).2 + ⌊s⌋)

theorem mainTime_mem (u : ℝ) : mainTime u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_mainTime : ContDiff ℝ ∞ mainTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_lineSlope : ContDiff ℝ ∞ D.lineSlope :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem contDiff_time : ContDiff ℝ ∞ fun p : ℝ × ℝ => D.time p.1 p.2 :=
  ((contDiff_mainTime.comp contDiff_fst).mul
    (contDiff_const.sub ((contDiff_cutoff _ _).comp contDiff_snd))).mul
    (contDiff_const.sub ((contDiff_cutoff _ _).comp (contDiff_const.sub contDiff_snd)))

theorem time_seam (u : ℝ) {s : ℝ} (hs : s ≤ D.eps ∨ 1 - D.eps ≤ s) : D.time u s = 0 := by
  have he : D.eps < 2 * D.eps := by linarith [D.margins.eps_pos]
  rcases hs with h | h
  · simp [time, cutoff_of_le he h]
  · simp [time, cutoff_of_le he (show 1 - s ≤ D.eps by linarith)]

theorem time_middle (u : ℝ) {s : ℝ} (hs : 2 * D.eps ≤ s) (hs' : s ≤ 1 - 2 * D.eps) :
    D.time u s = mainTime u := by
  have he : D.eps < 2 * D.eps := by linarith [D.margins.eps_pos]
  simp [time, cutoff_of_ge he hs, cutoff_of_ge he (show 2 * D.eps ≤ 1 - s by linarith)]

theorem time_mem (u s : ℝ) : D.time u s ∈ Icc (0 : ℝ) 1 := by
  have ha := cutoff_mem_Icc D.eps (2 * D.eps) s
  have hb := cutoff_mem_Icc D.eps (2 * D.eps) (1 - s)
  refine ⟨mul_nonneg (mul_nonneg (mainTime_mem u).1 (sub_nonneg.2 ha.2)) (sub_nonneg.2 hb.2), ?_⟩
  exact mul_le_one₀ (mul_le_one₀ (mainTime_mem u).2 (sub_nonneg.2 ha.2) (by linarith [ha.1]))
    (sub_nonneg.2 hb.2) (by linarith [hb.1])

theorem lineSlope_pos (u : ℝ) : 0 < D.lineSlope u := by
  have hv := Real.smoothTransition.le_one (2 * u)
  have hv0 := Real.smoothTransition.nonneg (2 * u)
  have hm : 0 < min D.slope D.mu := lt_min D.linear.slope_pos D.margins.mu_pos
  unfold lineSlope
  nlinarith [min_le_left D.slope D.mu, D.linear.slope_pos]

theorem lineSlope_le_slope (u : ℝ) : D.lineSlope u ≤ D.slope := by
  unfold lineSlope
  nlinarith [min_le_left D.slope D.mu, Real.smoothTransition.nonneg (2 * u)]

theorem lineSlope_le_mu {u : ℝ} (h : mainTime u ≠ 0) : D.lineSlope u ≤ D.mu := by
  have hu : 1 ≤ 2 * u := by
    by_contra hc
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hc]))
  simp [lineSlope, Real.smoothTransition.one_of_one_le hu]

/-- At time `0` the height is linear with the given slope in both zones. -/
theorem derivWithin_height_zero (i : Fin n) :
    (∀ s ∈ Icc (0 : ℝ) D.zeta,
      derivWithin (fun x => (D.family.arc 0 i x).2) (Icc 0 1) s = D.slope) ∧
    ∀ s ∈ Icc (1 - D.zeta) 1,
      derivWithin (fun x => (D.family.arc 0 i x).2) (Icc 0 1) s = D.slope := by
  have hz := D.linear.zone_le
  have hlt := D.margins.zeta_lt
  constructor
  · intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have heq : (fun x => (D.family.arc 0 i x).2) =ᶠ[𝓝[Icc 0 1] s] fun x => D.slope * x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show s < D.zone by linarith [hs.2])), self_mem_nhdsWithin] with x hx hx'
      exact D.linear.bottom i x ⟨hx'.1, hx.le⟩
    rw [heq.derivWithin_eq_of_mem hsI,
      ((hasDerivAt_id' s).hasDerivWithinAt.const_mul D.slope).derivWithin (uniqueDiffOn_Icc zero_lt_one s hsI),
      mul_one]
  · intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have heq : (fun x => (D.family.arc 0 i x).2) =ᶠ[𝓝[Icc 0 1] s]
        fun x => 1 - D.slope * (1 - x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show 1 - D.zone < s by linarith [hs.1])), self_mem_nhdsWithin] with x hx hx'
      exact D.linear.top i x ⟨hx.le, hx'.2⟩
    rw [heq.derivWithin_eq_of_mem hsI,
      ((((hasDerivAt_id' s).hasDerivWithinAt.const_sub 1).const_mul D.slope).const_sub 1).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hsI)]
    ring

/-- The height at any time has zones of slope at least that of the connecting strands. -/
theorem slopeZone (u : ℝ) (i : Fin n) :
    SlopeZone D.eps D.zeta (D.lineSlope u) fun x => (D.family.arc (mainTime u) i x).2 := by
  refine ⟨D.margins.eps_pos, D.margins.eps_lt, D.margins.zeta_le, D.lineSlope_pos u,
    (D.family.contDiffOn_height _ i).differentiableOn (by simp), D.family.height_zero _ i,
    D.family.height_one _ i, fun s hs => (D.family.isArcMotion.mem_openCylinder _ i s hs).2,
    fun s hs => ?_, fun s hs => ?_⟩ <;>
  by_cases hw : mainTime u = 0
  · rw [hw, (D.derivWithin_height_zero i).1 s hs]
    exact D.lineSlope_le_slope u
  · rw [D.family.derivWithin_height _ i ⟨hs.1, by linarith [hs.2, D.margins.zeta_le]⟩]
    exact (D.lineSlope_le_mu hw).trans (D.margins.slope_bottom _ (mainTime_mem u) i s hs)
  · rw [hw, (D.derivWithin_height_zero i).2 s hs]
    exact D.lineSlope_le_slope u
  · rw [D.family.derivWithin_height _ i ⟨by linarith [hs.1, D.margins.zeta_le], hs.2⟩]
    exact (D.lineSlope_le_mu hw).trans (D.margins.slope_top _ (mainTime_mem u) i s hs)

/-- In the middle a block is the arc. -/
theorem block_middle (u : ℝ) (i : Fin n) {s : ℝ} (hs : 3 * D.eps ≤ s)
    (hs' : s ≤ 1 - 3 * D.eps) : D.block u i s = D.family.arc (mainTime u) i s := by
  have he := D.margins.eps_pos
  exact Prod.ext (by simp only [block, D.time_middle u (by linarith) (by linarith : s ≤ 1 - 2 * D.eps)])
    ((D.slopeZone u i).blend_of_mem hs hs')

/-- The disc coordinate of a block stays in the open disc. -/
theorem block_mem_disc (u : ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(D.block u i s).1‖ < 1 := by
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa [block] using (D.family.isArcMotion.zero_mem (D.time u 0) i).1
  rcases hs.2.eq_or_lt with rfl | h1
  · simpa [block] using (D.family.isArcMotion.one_mem (D.time u 1) i).1
  simpa [block] using (D.family.isArcMotion.mem_openCylinder (D.time u s) i s ⟨h0, h1⟩).1

/-- The height of a block over one period. -/
theorem block_height_mem (u : ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (D.block u i s).2 ∈ Ico (0 : ℝ) 1 := by
  rcases hs.1.eq_or_lt with rfl | h0
  · have h := (D.slopeZone u i).blend_of_le (s := 0) (by linarith [D.margins.eps_pos])
    simp only [block, h, mul_zero]
    exact ⟨le_rfl, zero_lt_one⟩
  · exact Ioo_subset_Ico_self ((D.slopeZone u i).blend_mem_Ioo ⟨h0, hs.2⟩)

/-- Two points of blocks over one point of the disc at one height in the lower zone agree. -/
theorem eq_of_mem_bottom {u : ℝ} {i j : Fin n} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) D.zeta)
    (hs' : s' ∈ Icc (0 : ℝ) D.zeta) (h : D.block u i s = D.block u j s') : i = j ∧ s = s' := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [block] at h1 h2
  have hmix : ∀ {i j : Fin n} {s s' : ℝ}, s ∈ Icc (0 : ℝ) D.zeta → s' ∈ Icc (0 : ℝ) D.zeta →
      s ≤ 2 * D.eps → 2 * D.eps < s' →
      blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) i x).2) s ≠
        blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) j x).2) s' := by
    intro i j s s' hs hs' hl hg
    refine ne_of_lt ?_
    calc blendHeight _ _ _ s ≤ D.lineSlope u * (2 * D.eps) := by
          rw [(D.slopeZone u i).blend_of_le hl]
          exact mul_le_mul_of_nonneg_left hl (D.lineSlope_pos u).le
      _ = blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) j x).2)
            (2 * D.eps) := ((D.slopeZone u j).blend_of_le le_rfl).symm
      _ < _ := (D.slopeZone u j).strictMonoOn_blend ⟨by linarith, by linarith⟩ hs' hg
  rcases le_or_gt s (2 * D.eps) with hl | hl <;> rcases le_or_gt s' (2 * D.eps) with hl' | hl'
  · rw [(D.slopeZone u i).blend_of_le hl, (D.slopeZone u j).blend_of_le hl'] at h2
    obtain rfl : s = s' := mul_left_cancel₀ (D.lineSlope_pos u).ne' h2
    refine ⟨?_, rfl⟩
    by_contra hij
    exact D.margins.sep_bottom (D.time u s) (D.time_mem u s) i j hij s hs s hs h1
  · exact absurd h2 (hmix hs hs' hl hl')
  · exact absurd h2.symm (hmix hs' hs hl' hl)
  · rw [D.time_middle u hl.le (by linarith [hs.2]), D.time_middle u hl'.le (by linarith [hs'.2])] at h1
    obtain rfl : i = j := by
      by_contra hij
      exact D.margins.sep_bottom _ (mainTime_mem u) i j hij s hs s' hs' h1
    exact ⟨rfl, (D.slopeZone u i).strictMonoOn_blend.injOn hs hs' h2⟩

/-- Two points of blocks over one point of the disc at one height in the upper zone agree. -/
theorem eq_of_mem_top {u : ℝ} {i j : Fin n} {s s' : ℝ} (hs : s ∈ Icc (1 - D.zeta) 1)
    (hs' : s' ∈ Icc (1 - D.zeta) 1) (h : D.block u i s = D.block u j s') : i = j ∧ s = s' := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [block] at h1 h2
  have hline : ∀ {i : Fin n} {s : ℝ}, 1 - 2 * D.eps ≤ s →
      blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) i x).2) s =
        1 - D.lineSlope u * (1 - s) := fun {i s} hl => by
    have := (D.slopeZone u i).flip.blend_of_le (s := 1 - s) (by linarith)
    rw [blendHeight_reflectHeight, sub_sub_cancel] at this
    linarith
  have hmix : ∀ {i j : Fin n} {s s' : ℝ}, s ∈ Icc (1 - D.zeta) 1 → s' ∈ Icc (1 - D.zeta) 1 →
      s < 1 - 2 * D.eps → 1 - 2 * D.eps ≤ s' →
      blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) i x).2) s ≠
        blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) j x).2) s' := by
    intro i j s s' hs hs' hl hg
    refine ne_of_lt ?_
    calc blendHeight _ _ _ s
        < blendHeight D.eps (D.lineSlope u) (fun x => (D.family.arc (mainTime u) i x).2)
            (1 - 2 * D.eps) :=
          (D.slopeZone u i).strictMonoOn_blend_top hs ⟨by linarith, by linarith⟩ hl
      _ = 1 - D.lineSlope u * (1 - (1 - 2 * D.eps)) := hline le_rfl
      _ ≤ _ := by
          rw [hline hg]
          nlinarith [D.lineSlope_pos u]
  rcases le_or_gt (1 - 2 * D.eps) s with hl | hl <;> rcases le_or_gt (1 - 2 * D.eps) s' with hl' | hl'
  · rw [hline hl, hline hl'] at h2
    obtain rfl : s = s' := by
      have := mul_left_cancel₀ (D.lineSlope_pos u).ne' (sub_right_injective h2)
      linarith
    refine ⟨?_, rfl⟩
    by_contra hij
    exact D.margins.sep_top (D.time u s) (D.time_mem u s) i j hij s hs s hs h1
  · exact absurd h2.symm (hmix hs' hs hl' hl)
  · exact absurd h2 (hmix hs hs' hl hl')
  · rw [D.time_middle u (by linarith [hs.1]) hl.le, D.time_middle u (by linarith [hs'.1]) hl'.le] at h1
    obtain rfl : i = j := by
      by_contra hij
      exact D.margins.sep_top _ (mainTime_mem u) i j hij s hs s' hs' h1
    exact ⟨rfl, (D.slopeZone u i).strictMonoOn_blend_top.injOn hs hs' h2⟩

/-- A height near the bottom is less than one beyond the lower zone. -/
theorem height_lt_of_bottom {u : ℝ} {i j : Fin n} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 * D.eps))
    (hs' : s' ∈ Icc D.zeta 1) : (D.block u i s).2 < (D.block u j s').2 := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  have h1 : (D.block u i s).2 < D.nu :=
    ((D.slopeZone u i).blend_le ⟨hs.1, by linarith [hs.2]⟩).trans_lt
      (D.margins.small _ (mainTime_mem u) i s hs)
  refine h1.trans_le ?_
  have hh := D.margins.high _ (mainTime_mem u) j s' hs'
  rcases le_total s' (1 - 3 * D.eps) with h | h
  · simp only [block, (D.slopeZone u j).blend_of_mem (by linarith [hs'.1]) h]
    exact hh
  · have := (D.slopeZone u j).flip.blend_le (s := 1 - s') ⟨by linarith [hs'.2], by linarith⟩
    rw [blendHeight_reflectHeight, reflectHeight, sub_sub_cancel] at this
    simp only [block]
    linarith

/-- A height beyond the upper zone is less than one near the top. -/
theorem height_lt_of_top {u : ℝ} {i j : Fin n} {s s' : ℝ} (hs : s ∈ Icc 0 (1 - D.zeta))
    (hs' : s' ∈ Icc (1 - 3 * D.eps) 1) : (D.block u i s).2 < (D.block u j s').2 := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  have h2 : 1 - D.nu < (D.block u j s').2 := by
    have h := (D.slopeZone u j).flip.blend_le (s := 1 - s')
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    rw [blendHeight_reflectHeight, reflectHeight, sub_sub_cancel] at h
    have := D.margins.large _ (mainTime_mem u) j s' hs'
    simp only [block]
    linarith
  refine lt_of_le_of_lt ?_ h2
  have hh := D.margins.low _ (mainTime_mem u) i s hs
  rcases le_total (3 * D.eps) s with h | h
  · simp only [block, (D.slopeZone u i).blend_of_mem h (by linarith [hs.2])]
    exact hh
  · exact ((D.slopeZone u i).blend_le ⟨hs.1, by linarith⟩).trans hh

/-- **Blocks are embedded over one period.** -/
theorem block_injective (u : ℝ) (i j : Fin n) {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) (h : D.block u i s = D.block u j s') : i = j ∧ s = s' := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  have h2 := congrArg Prod.snd h
  rcases le_or_gt s (3 * D.eps) with a | a
  · rcases le_or_gt s' D.zeta with b | b
    · exact D.eq_of_mem_bottom ⟨hs.1, by linarith⟩ ⟨hs'.1, b⟩ h
    · exact absurd h2 (D.height_lt_of_bottom ⟨hs.1, a⟩ ⟨b.le, hs'.2.le⟩).ne
  rcases le_or_gt s' (3 * D.eps) with a' | a'
  · rcases le_or_gt s D.zeta with b | b
    · exact D.eq_of_mem_bottom ⟨hs.1, b⟩ ⟨hs'.1, by linarith⟩ h
    · exact absurd h2 (D.height_lt_of_bottom ⟨hs'.1, a'⟩ ⟨b.le, hs.2.le⟩).ne'
  rcases le_or_gt (1 - 3 * D.eps) s with c | c
  · rcases le_or_gt (1 - D.zeta) s' with b | b
    · exact D.eq_of_mem_top ⟨by linarith, hs.2.le⟩ ⟨b, hs'.2.le⟩ h
    · exact absurd h2 (D.height_lt_of_top ⟨hs'.1, b.le⟩ ⟨c, hs.2.le⟩).ne'
  rcases le_or_gt (1 - 3 * D.eps) s' with c' | c'
  · rcases le_or_gt (1 - D.zeta) s with b | b
    · exact D.eq_of_mem_top ⟨b, hs.2.le⟩ ⟨by linarith, hs'.2.le⟩ h
    · exact absurd h2 (D.height_lt_of_top ⟨hs.1, b.le⟩ ⟨c', hs'.2.le⟩).ne
  rw [D.block_middle u i a.le c.le, D.block_middle u j a'.le c'.le] at h
  exact D.family.isArcMotion.injective _ i j s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ h

/-- A block is smooth in both parameters. -/
theorem contDiffOn_block (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.block p.1 i p.2) (univ ×ˢ Icc 0 1) := by
  have hF := D.family.isArcMotion.contDiffOn i
  have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (D.family.arc (D.time p.1 p.2) i p.2).1)
      (univ ×ˢ Icc 0 1) :=
    contDiff_fst.comp_contDiffOn (hF.comp (f := fun p : ℝ × ℝ => (D.time p.1 p.2, p.2))
      (D.contDiff_time.prodMk contDiff_snd).contDiffOn fun _ hp => ⟨mem_univ _, hp.2⟩)
  have hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (D.family.arc (mainTime p.1) i p.2).2)
      (univ ×ˢ Icc 0 1) :=
    contDiff_snd.comp_contDiffOn (hF.comp (f := fun p : ℝ × ℝ => (mainTime p.1, p.2))
      ((contDiff_mainTime.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp => ⟨mem_univ _, hp.2⟩)
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => D.lineSlope p.1 := D.contDiff_lineSlope.comp contDiff_fst
  refine hz.prodMk ((hh.add (((contDiff_cutoff _ _).comp contDiff_snd).contDiffOn.mul
    ((hq.mul contDiff_snd).contDiffOn.sub hh))).add
    (((contDiff_cutoff _ _).comp (contDiff_const.sub contDiff_snd)).contDiffOn.mul
      ((contDiff_const.sub (hq.mul (contDiff_const.sub contDiff_snd))).contDiffOn.sub hh)))

/-- The strand away from the seams. -/
theorem curve_eventuallyEq {u₀ s₀ : ℝ} (i : Fin n) (h : Int.fract s₀ ≠ 0) :
    (fun p : ℝ × ℝ => D.curve p.1 i p.2) =ᶠ[𝓝 (u₀, s₀)] fun p =>
      ((D.block p.1 ((D.next ^ ⌊s₀⌋) i) (p.2 - ⌊s₀⌋)).1,
        (D.block p.1 ((D.next ^ ⌊s₀⌋) i) (p.2 - ⌊s₀⌋)).2 + ⌊s₀⌋) := by
  have hlt : (⌊s₀⌋ : ℝ) < s₀ := by
    rw [← sub_pos]
    exact lt_of_le_of_ne (Int.fract_nonneg s₀) (Ne.symm h)
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
    (show s₀ ∈ Ioo (⌊s₀⌋ : ℝ) (⌊s₀⌋ + 1) from ⟨hlt, Int.lt_floor_add_one s₀⟩)] with p hp
  have hfl : ⌊p.2⌋ = ⌊s₀⌋ := Int.floor_eq_iff.2 ⟨hp.1.le, hp.2⟩
  simp only [curve, Int.fract, hfl]

/-- The strand near a seam. -/
theorem curve_eventuallyEq_seam (u₀ : ℝ) (i : Fin n) (k : ℤ) :
    (fun p : ℝ × ℝ => D.curve p.1 i p.2) =ᶠ[𝓝 (u₀, (k : ℝ))] fun p =>
      (seamCurve D.family D.next ((D.next ^ (k - 1)) i) (p.2 - k),
        D.lineSlope p.1 * (p.2 - k) + k) := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_le
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
    (show (k : ℝ) ∈ Ioo ((k : ℝ) - D.eps) (k + D.eps) from ⟨by linarith, by linarith⟩)] with p hp
  have hp1 : (k : ℝ) - D.eps < p.2 := hp.1
  have hp2 : p.2 < (k : ℝ) + D.eps := hp.2
  rcases le_or_gt (k : ℝ) p.2 with hk | hk
  · have hfl : ⌊p.2⌋ = k := Int.floor_eq_iff.2 ⟨hk, by linarith⟩
    have hx : p.2 - k ≤ D.eps := by linarith
    have hidx : D.next ((D.next ^ (k - 1)) i) = (D.next ^ k) i := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    refine Prod.ext ?_ ?_
    · simp only [curve, block, Int.fract, hfl, seamCurve, if_pos (sub_nonneg.2 hk), hidx,
        D.time_seam p.1 (Or.inl hx)]
    · simp only [curve, block, Int.fract, hfl,
        (D.slopeZone p.1 _).blend_of_le (show p.2 - k ≤ 2 * D.eps by linarith)]
  · have hfl : ⌊p.2⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract p.2 = 1 + (p.2 - k) := by rw [Int.fract, hfl]; push_cast; ring
    refine Prod.ext ?_ ?_
    · simp only [curve, block, hfr, hfl, seamCurve, if_neg (not_le.2 (sub_neg.2 hk)),
        D.time_seam p.1 (Or.inr (show 1 - D.eps ≤ 1 + (p.2 - k) by linarith))]
    · have hb := (D.slopeZone p.1 ((D.next ^ (k - 1)) i)).flip.blend_of_le
        (s := 1 - (1 + (p.2 - k))) (by linarith)
      rw [blendHeight_reflectHeight, sub_sub_cancel] at hb
      simp only [curve, block, hfr, hfl]
      push_cast
      linarith

/-- The strands are smooth in both parameters. -/
theorem contDiff_curve (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => D.curve p.1 i p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨u₀, s₀⟩ := p
  by_cases h : Int.fract s₀ = 0
  · have hs : s₀ = ((⌊s₀⌋ : ℤ) : ℝ) := by linarith [Int.fract_add_floor s₀]
    rw [hs]
    refine ContDiffAt.congr_of_eventuallyEq ?_ (D.curve_eventuallyEq_seam u₀ i ⌊s₀⌋)
    refine ContDiffAt.prodMk ?_ (((D.contDiff_lineSlope.comp contDiff_fst).mul
      (contDiff_snd.sub contDiff_const)).add contDiff_const).contDiffAt
    refine ContDiffAt.comp (g := seamCurve D.family D.next ((D.next ^ (⌊s₀⌋ - 1)) i))
      (f := fun p : ℝ × ℝ => p.2 - ((⌊s₀⌋ : ℤ) : ℝ)) _ ?_ (contDiff_snd.sub contDiff_const).contDiffAt
    simpa using D.seam _
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (D.curve_eventuallyEq i h)
    have hmem : ((u₀, s₀ - ⌊s₀⌋) : ℝ × ℝ) ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, lt_of_le_of_ne (Int.fract_nonneg s₀) (Ne.symm h), Int.fract_lt_one s₀⟩
    have hb := ((D.contDiffOn_block ((D.next ^ ⌊s₀⌋) i)).mono
      (prod_mono Subset.rfl Ioo_subset_Icc_self)).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
    have hc := hb.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - ⌊s₀⌋)) (u₀, s₀)
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffAt
    exact hc.fst.prodMk (hc.snd.add contDiffAt_const)

theorem contDiff_curve_fixed (u : ℝ) (i : Fin n) : ContDiff ℝ ∞ (D.curve u i) :=
  (D.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)

/-- The velocity at a seam. -/
theorem deriv_curve_snd_seam (u : ℝ) (i : Fin n) (k : ℤ) :
    (deriv (D.curve u i) k).2 = D.lineSlope u := by
  have he : (fun s => (D.curve u i s).2) =ᶠ[𝓝 (k : ℝ)] fun s => D.lineSlope u * (s - k) + k :=
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      (D.curve_eventuallyEq_seam u i k))).mono fun s hs => congrArg Prod.snd hs
  have hd := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (k : ℝ)
    ((D.contDiff_curve_fixed u i).differentiable (by simp) (k : ℝ)).hasDerivAt
  have h2 : HasDerivAt (fun s => D.lineSlope u * (s - k) + k) (D.lineSlope u * 1) (k : ℝ) :=
    (((hasDerivAt_id' (k : ℝ)).sub_const _).const_mul _).add_const _
  rw [mul_one] at h2
  exact hd.unique (h2.congr_of_eventuallyEq he)

/-- The velocity away from the seams is that of a block. -/
theorem deriv_curve_eq (u : ℝ) (i : Fin n) {s : ℝ} (h : Int.fract s ≠ 0) :
    deriv (D.curve u i) s =
      derivWithin (D.block u ((D.next ^ ⌊s⌋) i)) (Icc 0 1) (Int.fract s) := by
  set b := D.block u ((D.next ^ ⌊s⌋) i)
  have he : D.curve u i =ᶠ[𝓝 s] fun x => ((b (x - ⌊s⌋)).1, (b (x - ⌊s⌋)).2 + ⌊s⌋) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (D.curve_eventuallyEq i h)
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (s - ⌊s⌋) :=
    Icc_mem_nhds (lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm h)) (Int.fract_lt_one s)
  have hd : DifferentiableWithinAt ℝ b (Icc 0 1) (s - ⌊s⌋) :=
    ((D.contDiffOn_block _).comp (f := fun x : ℝ => (u, x))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => ⟨mem_univ _, hx⟩).differentiableOn
      (by simp) _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [he.deriv_eq]
  have h1 : HasDerivAt (fun x => b (x - ⌊s⌋)) (derivWithin b (Icc 0 1) (s - ⌊s⌋)) s :=
    (hd.hasDerivWithinAt.hasDerivAt hnhds).comp_sub_const s _
  have h2 := h1.add_const (((0 : ℂ), (⌊s⌋ : ℝ)) : ℂ × ℝ)
  rw [show (fun x => ((b (x - ⌊s⌋)).1, (b (x - ⌊s⌋)).2 + ⌊s⌋)) =
    fun x => b (x - ⌊s⌋) + (((0 : ℂ), (⌊s⌋ : ℝ)) : ℂ × ℝ) by
      funext x; exact Prod.ext (by simp) rfl]
  exact h2.deriv

/-- In the zones the vertical velocity of a block is the slope of the blended height. -/
theorem derivWithin_block_snd (u : ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (derivWithin (D.block u i) (Icc 0 1) s).2 = derivWithin
      (blendHeight D.eps (D.lineSlope u) fun x => (D.family.arc (mainTime u) i x).2)
      (Icc 0 1) s := by
  have hd : DifferentiableWithinAt ℝ (D.block u i) (Icc 0 1) s :=
    ((D.contDiffOn_block i).comp (f := fun x : ℝ => (u, x))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => ⟨mem_univ _, hx⟩).differentiableOn
      (by simp) s hs
  exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs) |>.symm

/-- The strands are immersed, and rise outside the middle. -/
theorem deriv_curve_cases (u : ℝ) (i : Fin n) (s : ℝ) :
    0 < (deriv (D.curve u i) s).2 ∨ Int.fract s ∈ Icc (0 : ℝ) 1 ∧ deriv (D.curve u i) s =
      derivWithin (D.family.arc (mainTime u) ((D.next ^ ⌊s⌋) i)) (Icc 0 1) (Int.fract s) := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hI : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  by_cases h : Int.fract s = 0
  · refine Or.inl ?_
    rw [show s = ((⌊s⌋ : ℤ) : ℝ) by linarith [Int.fract_add_floor s], D.deriv_curve_snd_seam]
    exact D.lineSlope_pos u
  rw [D.deriv_curve_eq u i h]
  rcases le_or_gt (Int.fract s) D.zeta with hb | hb
  · refine Or.inl ?_
    rw [D.derivWithin_block_snd u _ hI]
    exact (D.slopeZone u _).derivWithin_blend_pos ⟨hI.1, hb⟩
  rcases le_or_gt (1 - D.zeta) (Int.fract s) with ht | ht
  · refine Or.inl ?_
    rw [D.derivWithin_block_snd u _ hI]
    exact (D.slopeZone u _).derivWithin_blend_pos_top ⟨ht, hI.2⟩
  refine Or.inr ⟨hI, Filter.EventuallyEq.derivWithin_eq_of_mem ?_ hI⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (show 3 * D.eps < Int.fract s by linarith)
      (show Int.fract s < 1 - 3 * D.eps by linarith))] with x hx
  exact D.block_middle u _ hx.1.le hx.2.le

/-- The closing as a strand family. -/
def strandFamily : StrandFamily n where
  next := D.next
  curve := D.curve
  contDiff := D.contDiff_curve
  curve_add_one u i s := by
    have hi : (D.next ^ (⌊s⌋ + 1)) i = (D.next ^ ⌊s⌋) (D.next i) := by rw [zpow_add_one]; rfl
    simp only [curve, Int.floor_add_one, Int.fract_add_one, hi, Int.cast_add, Int.cast_one, add_assoc]
  mem_disc u i s := D.block_mem_disc u _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  deriv_ne_zero u i s h0 := by
    rcases D.deriv_curve_cases u i s with h | ⟨hI, h⟩
    · rw [h0] at h; exact lt_irrefl _ h
    · exact D.family.isArcMotion.derivWithin_ne_zero _ _ _ hI (h ▸ h0)
  height_mem u i s hs := by
    simpa [curve, Int.floor_eq_zero_iff.2 hs, Int.fract_eq_self.2 hs] using D.block_height_mem u i hs
  injective u i j s hs s' hs' h := by
    simp only [curve, Int.floor_eq_zero_iff.2 hs, Int.fract_eq_self.2 hs,
      Int.floor_eq_zero_iff.2 hs', Int.fract_eq_self.2 hs', zpow_zero, Equiv.Perm.one_apply,
      Int.cast_zero, add_zero] at h
    exact D.block_injective u i j hs hs' h

/-- The family begins with the closed member at time `0`. -/
theorem image_carrier_zero :
    closureMap '' D.strandFamily.carrier 0 = closureMap '' D.family.carrier 0 := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_lt
  have hw : mainTime 0 = 0 := by simp [mainTime, Real.smoothTransition.zero_of_nonpos]
  have hq : D.lineSlope 0 = D.slope := by simp [lineSlope, Real.smoothTransition.zero]
  have hb : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.block 0 i s = D.family.arc 0 i s := by
    intro i s hs
    have ht : D.time 0 s = 0 := by simp [time, hw]
    refine Prod.ext (by simp [block, ht]) ?_
    have hZ := D.slopeZone 0 i
    rw [hw, hq] at hZ
    simp only [block, hw, hq]
    rcases le_or_gt s (3 * D.eps) with h | h
    · rw [hZ.blend_of_le_half
        (by linarith [D.linear.zone_le]), D.linear.bottom i s ⟨hs.1, by linarith⟩]
      ring
    rcases le_or_gt (1 - 3 * D.eps) s with h' | h'
    · have hb := hZ.flip.blend_of_le_half (s := 1 - s)
        (by linarith [D.linear.zone_le])
      rw [blendHeight_reflectHeight, reflectHeight, sub_sub_cancel,
        D.linear.top i s ⟨by linarith, hs.2⟩] at hb
      rw [D.linear.top i s ⟨by linarith, hs.2⟩]
      linarith
    · exact hZ.blend_of_mem h.le h'.le
  have hc : ∀ i, ∀ s ∈ Ico (0 : ℝ) 1, D.curve 0 i s = D.family.arc 0 i s := fun i s hs => by
    simp [curve, Int.floor_eq_zero_iff.2 hs, Int.fract_eq_self.2 hs, hb i s (Ico_subset_Icc_self hs)]
  refine Subset.antisymm (image_mono (iUnion_subset fun i => ?_)) ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.2 ⟨i, s, Ico_subset_Icc_self hs, (hc i s hs).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    rcases hs.2.eq_or_lt with rfl | h1
    · refine ⟨_, mem_iUnion.2 ⟨D.next i, 0, left_mem_Ico.2 zero_lt_one, rfl⟩, ?_⟩
      show closureMap (D.curve 0 (D.next i) 0) = _
      rw [hc _ 0 (left_mem_Ico.2 zero_lt_one), show D.family.arc 0 (D.next i) 0 =
        ((D.family.arc 0 i 1).1, 0) from Prod.ext (D.feet i).symm (D.family.height_zero 0 _)]
      conv_rhs => rw [show D.family.arc 0 i 1 = ((D.family.arc 0 i 1).1, 0 + ((1 : ℤ) : ℝ)) from
        Prod.ext rfl (by simp [D.family.height_one])]
      rw [closureMap_add_int ((D.family.arc 0 i 1).1, 0) 1]
    · exact ⟨_, mem_iUnion.2 ⟨i, s, ⟨hs.1, h1⟩, rfl⟩,
        congrArg closureMap (hc i s ⟨hs.1, h1⟩)⟩

/-- If the member at time `1` is monotone, so is the closing there. -/
theorem deriv_curve_one_pos
    (hmono : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (derivWithin (D.family.arc 1 i) (Icc 0 1) t).2)
    (i : Fin n) (s : ℝ) : 0 < (deriv (D.strandFamily.curve 1 i) s).2 := by
  rcases D.deriv_curve_cases 1 i s with h | ⟨hI, h⟩
  · exact h
  · show 0 < (deriv (D.curve 1 i) s).2
    rw [h, show mainTime 1 = 1 by norm_num [mainTime, Real.smoothTransition.one]]
    exact hmono _ _ hI

end ClosingData

end Knot
