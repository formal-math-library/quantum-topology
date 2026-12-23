/-
The pictures of the framed links before and after a handle slide.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxFrames
import Canon.Lemmas.FurtherNotions.KirbySlide.StraightSlide

/-!
# The pictures of a handle slide

A handle slide in straight position has an upright box in which the framed links before and after
the slide differ.  Before the slide the picture shows two vertical strands there.  After the slide
the first strand turns back: the picture shows a maximum, a minimum and a vertical strand.

## Main definitions

* `FurtherNotions.KirbySlide.slideBands`: the bands of a handle slide over two plane curves.

## Main results

* `FurtherNotions.KirbySlide.showsCurves_slideCurves`: the picture before the slide.
* `FurtherNotions.KirbySlide.showsCurves_slidCurves`: the picture after the slide.
-/

open Set Function Filter Metric Topology Skein CategoryTheory
open RibbonGraphB hiding strands
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open RelativeHandlebody RelativeHandlebody.OneHandlebody

/-- At the parameter `y` the curve `c` in the plane runs along the curve `γ` of the box, past the
point with parameter `r`, in the direction `σ`. -/
def FollowsAt (c : ℝ → ℂ) (y : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (σ r : ℝ) : Prop :=
  ∃ m, 0 < m * σ ∧ ∀ᶠ z in 𝓝 y, c z = slidePlane (γ (r + m * (z - y)))

/-- The picture plane in the box depends continuously on the coordinates. -/
theorem continuous_slidePlane : Continuous slidePlane :=
  Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : ℝ × ℝ × ℝ =>
    (q.2.1 - 1 / 2, 11 / 20 * (q.2.2 - 1 / 2))) (by fun_prop)

/-- The box is drawn in the rectangle with half sides `1 / 2` and `11 / 40`. -/
theorem abs_slidePlane_le {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    |(slidePlane q).re| ≤ 1 / 2 ∧ |(slidePlane q).im| ≤ 11 / 40 := by
  obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := hq
  constructor <;> rw [abs_le] <;> constructor <;> simp [slidePlane] <;> simp at h1 h2 h3 h4 <;>
    linarith

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide) {c : Fin 2 → ℝ → ℂ}
  {γ : ℝ → ℝ × ℝ × ℝ} {i : Fin 2} {y σ r : ℝ}

variable (c) in
/-- The bands of a handle slide in straight position over the plane curves `c`. -/
abbrev slideBands : Fin (S.count + 2) → ℝ × ℝ → V.region.Front :=
  Fin.append S.bands fun i => uprightBand S.piece (c i)

/-- Where one of the plane curves runs along a curve in the middle of the box, so does the band over
it. -/
theorem FollowsAt.runsAt (h : FollowsAt (c i) y γ σ r) (hγ : Continuous γ)
    (hr : γ r ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (h2 : ∀ x, (γ x).1 = 1 / 2) :
    RunsAt S.centre S.scale V (slideBands S c) (Fin.natAdd S.count i) y γ σ r := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, ?_⟩
  have hc : Continuous fun z : ℝ × ℝ => slidePlane (γ (r + m * (z.1 - y))) :=
    continuous_slidePlane.comp (hγ.comp (by fun_prop))
  have h0 : slidePlane (γ (r + m * (y - y))) = slidePlane (γ r) := by
    rw [sub_self, mul_zero, add_zero]
  have hb := abs_slidePlane_le hr
  have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, 0), |(slidePlane (γ (r + m * (z.1 - y)))).re| < 3 / 4 :=
    (Complex.continuous_re.comp hc).abs.continuousAt.eventually_lt_const
      (show |(slidePlane (γ (r + m * (y - y)))).re| < 3 / 4 by rw [h0]; linarith [hb.1])
  have h4 : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, 0), |(slidePlane (γ (r + m * (z.1 - y)))).im| < 139 / 500 :=
    (Complex.continuous_im.comp hc).abs.continuousAt.eventually_lt_const
      (show |(slidePlane (γ (r + m * (y - y)))).im| < 139 / 500 by rw [h0]; linarith [hb.2])
  have h5 : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, 0), |z.2| < 1 :=
    continuous_snd.abs.continuousAt.eventually_lt_const (by simp)
  filter_upwards [(continuous_fst.tendsto (y, (0 : ℝ))).eventually h, h3, h4, h5] with z hz h3 h4 h5
  have h6 : slidePoint S.centre S.scale (γ (r + m * (z.1 - y)) + (z.2, 0, 0)) =
      S.centre + S.scale • boxVector (slidePlane (γ (r + m * (z.1 - y))), z.2) := by
    rw [slidePoint]
    congr 4
    · simp [slidePlane]
    · simp [h2]
  rw [h6, slideBands, Fin.append_right, uprightBand, hz,
    widthClamp_of_abs_le one_pos (by linarith)]
  exact S.mem_trace _ ⟨h3.le, h4.le, h5.le⟩

/-- The unit cube is mapped into the box of a handle slide. -/
theorem mem_slideBox {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    (slidePlane q, q.1 - 1 / 2) ∈ slideBox := by
  have h := abs_slidePlane_le hq
  refine ⟨by linarith [h.1], by linarith [h.2], abs_le.2 ?_⟩
  have h1 := hq.1.1
  have h2 := hq.2.1
  simp at h1 h2
  constructor <;> simp <;> linarith

/-- The points of the box of a handle slide in straight position lie in the region of the picture.
-/
theorem slidePoint_mem_cut {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    slidePoint S.centre S.scale q ∈ V.cut (cutRadius fun _ => S.radius) :=
  S.mem_cut _ (mem_slideBox hq)

variable {C : Type*} [Category* C]

/-- The picture of a handle slide in the box. -/
theorem showsCurves_slideBands (hg : IsBandGerm (𝓡 3) (slideBands S c)) {slid : Bool}
    (hc : ∀ i y, c i y ∈ slideRegion)
    (h₁ : ∀ x ∈ boxCurves slid, ∀ r ∈ Icc (0 : ℝ) 1, ∃ i y, FollowsAt (c i) y x.1 x.2 r)
    (h₂ : ∀ i y, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, c i y = slidePlane q → ∃ x ∈ boxCurves slid,
      ∃ r ∈ Icc (0 : ℝ) 1, (x.1 r).2 = q.2 ∧ FollowsAt (c i) y x.1 x.2 r)
    (X : C) (u : AttachingMap → Bool → Arrow C) :
    ShowsCurves (toCube V.height ∘ slidePoint S.centre S.scale) slid X
      (V.picture (cutRadius fun _ => S.radius) (slideBands S c) X u) := by
  have hx : ∀ x ∈ boxCurves slid, ∀ r, (x.1 r).1 = 1 / 2 := by
    intro x hx r
    cases slid
    · rcases hx with rfl | rfl <;> rfl
    · rcases hx with rfl | rfl | rfl <;> rfl
  refine showsCurves_picture hg (isCut_cutRadius fun _ _ => S.radius_mem)
    (fun _ => slidePoint_mem_cut S) (fun x h r hr => ?_) (fun i y q h hm => ?_) X u
  · obtain ⟨i, y, h'⟩ := h₁ x h r hr
    exact ⟨_, y, h'.runsAt S (contDiff_of_mem_boxCurves h).1.continuous
      (mem_Icc_of_mem_boxCurves h hr) (hx x h)⟩
  · have h1 := (S.mem_trace _ (mem_slideBox h)).2.symm.trans hm.2
    have h3 : (slidePlane q, q.1 - 1 / 2) ∈ wideThick slideRegion := by
      have h := slideBox_subset (mem_slideBox h)
      exact mem_wideThick.2 ⟨closedBall_subset_slideRegion
        (closedBall_subset_closedBall (by norm_num) h.1), (abs_le.2 h.2).trans_lt one_lt_two⟩
    revert hm h1
    refine Fin.addCases (fun i hm h1 => ?_) (fun i hm h1 => ?_) i
    · rw [slideBands, Fin.append_left] at h1
      refine absurd ⟨_, h3, h1⟩ (disjoint_left.1 S.isPiece.disjoint ?_)
      rw [S.others_eq]
      exact ⟨i, y, 0, by simp, rfl⟩
    · rw [slideBands, Fin.append_right, uprightBand,
        widthClamp_of_abs_le one_pos (by norm_num)] at h1
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (S.isPiece.injOn h3 (mem_wideThick.2 ⟨hc i y, by simp⟩) h1)
      obtain ⟨x, hx', r, hr, h6, h7⟩ := h₂ i y q h h4.symm
      refine ⟨x, hx', r, hr, Prod.ext ((hx x hx' r).trans ?_) h6, h7.runsAt S
        (contDiff_of_mem_boxCurves hx').1.continuous (mem_Icc_of_mem_boxCurves hx' hr) (hx x hx')⟩
      have h5 : q.1 - 1 / 2 = 0 := h5
      linarith

/-! ### The curves in the plane -/

/-- The picture plane in the box, in the coordinates of the tube of a slide. -/
theorem slidePlane_eq {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    slidePlane q = slideTube ((q.2.2 - 1 / 2) / 4, 3 / 2 - 2 * q.2.1) := by
  obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := hq
  simp at h1 h2 h3 h4
  rw [slideTube_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)]
  refine Complex.ext ?_ ?_ <;> simp [slidePlane] <;> ring

/-- The tube of a slide near its beginning, in the coordinates of the box. -/
theorem slideTube_eq_slidePlane {s x : ℝ} (hs : |s| ≤ 1 / 4) (h1 : -1 ≤ x) (h2 : x ≤ 2) {d : ℝ} :
    slideTube (s, x) = slidePlane (d, 3 / 4 - x / 2, 1 / 2 + 4 * s) := by
  rw [slideTube_of_abs_le hs h1 h2]
  refine Complex.ext ?_ ?_ <;> simp [slidePlane] <;> ring

/-- Closed curves run along a curve of the box again after each period. -/
theorem FollowsAt.add_int {c : ℝ → ℂ} (h : FollowsAt c y γ σ r) (hc : Periodic c 1) (k : ℤ) :
    FollowsAt c (y + k) γ σ r := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, ?_⟩
  have h1 : Filter.Tendsto (fun z : ℝ => z - k) (𝓝 (y + k)) (𝓝 y) := by
    have : ContinuousAt (fun z : ℝ => z - k) (y + k) := by fun_prop
    simpa [ContinuousAt] using this
  filter_upwards [h1.eventually h] with z hz
  rw [← hc.sub_int_mul_eq k (x := z), mul_one, hz]
  congr 3
  ring

/-- A curve that runs straight through the box. -/
theorem followsAt_line {c : ℝ → ℂ} {x : ℝ} (hc : Periodic c 1)
    (h : ∀ s, |s| ≤ 1 / 4 → c s = slideTube (s, x)) (hx : x ∈ Icc (-1 : ℝ) 2)
    (hr : r ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    FollowsAt c ((r - 1 / 2) / 4 + k) (fun t => (1 / 2, 3 / 4 - x / 2, t)) 1 r := by
  refine FollowsAt.add_int ⟨4, by norm_num, ?_⟩ hc k
  have h1 : |(r - 1 / 2) / 4| < 1 / 4 := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const h1] with z hz
  rw [h z hz.le, slideTube_eq_slidePlane hz.le hx.1 hx.2]
  congr 3
  ring

/-- The points of such a curve in the box. -/
theorem exists_eq_of_line {c : ℝ → ℂ} {x : ℝ} (hc : Periodic c 1)
    (h : ∀ s, |s| ≤ 1 / 4 → c s = slideTube (s, x))
    (hout : ∀ s, 1 / 4 ≤ |s| → |s| ≤ 1 / 2 → ∀ z : ℝ × ℝ, |z.1| ≤ 1 / 8 →
      z.2 ∈ Ioo (-1 : ℝ) 2 → c s ≠ slideTube z) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hy : c y = slidePlane q) :
    q.2.1 = 3 / 4 - x / 2 ∧ ∃ k : ℤ, y = (q.2.2 - 1 / 2) / 4 + k := by
  rw [slidePlane_eq hq] at hy
  obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := hq
  simp at h1 h2 h3 h4
  have h5 := abs_sub_round y
  have h6 : c (y - round y) = slideTube ((q.2.2 - 1 / 2) / 4, 3 / 2 - 2 * q.2.1) := by
    rw [← hy, ← hc.sub_int_mul_eq (round y) (x := y), mul_one]
  have h7 : |(q.2.2 - 1 / 2) / 4| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have h8 : |y - round y| < 1 / 4 := by
    by_contra! h8
    exact hout _ h8 h5 _ h7 ⟨by simp; linarith, by simp; linarith⟩ h6
  rw [h _ h8.le] at h6
  obtain ⟨h9, k, hk⟩ := slideTube_eq_slideTube h6
  simp only at h9 hk
  exact ⟨by linarith, round y - k, by push_cast; linarith⟩

/-- The coordinates of the maximum and of the minimum in the picture plane. -/
theorem slidePlane_squeeze (top : Bool) (x : ℝ) :
    slidePlane (RibbonGraphB.squeeze top (turnArc (1 / 4) (1 / 2) top x)) =
      ⟨smoothStep (1 / 3) (2 / 3) x / 4 - 1 / 4, outward top * (1 - arcHeight x) * (11 / 40)⟩ := by
  cases top <;> refine Complex.ext ?_ ?_ <;>
    simp [slidePlane, RibbonGraphB.squeeze, turnArc, level, outward] <;> ring

/-- The first arc. -/
theorem slideLoop_eq_false {z : ℝ} (hz : z ∈ Icc (-1 / 14 : ℝ) (1 / 7)) : slideLoop z =
    slidePlane (RibbonGraphB.squeeze false (turnArc (1 / 4) (1 / 2) false (14 * z))) := by
  have h1 := smoothStep_nonneg (1 / 3) (2 / 3) (14 * z)
  have h2 := smoothStep_le_one (1 / 3) (2 / 3) (14 * z)
  have h3 := arcHeight_le_half (14 * z)
  rw [slidePlane_squeeze]
  rcases le_total 0 z with h0 | h0
  · have h4 := slideLoop_arc (σ := 7 * z / 4) ⟨by linarith, by linarith [hz.2]⟩
    have h5 : -1 ≤ arcHeight (14 * z) := by
      rcases le_total (14 * z) 1 with h | h
      · linarith [arcHeight_nonneg ⟨by linarith, h⟩]
      · rw [arcHeight_of_ge (by linarith)]
        linarith [hz.2]
    rw [show 4 * (7 * z / 4) / 7 = z by ring, slideArc, if_pos (by linarith [hz.2]),
      show 8 * (7 * z / 4) = 14 * z by ring, slideTube_of_abs_le
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)] at h4
    rw [h4]
    refine Complex.ext ?_ ?_ <;> simp [outward] <;> ring
  · have h4 := slideLoop_strand (σ := 7 / 4 + 7 * z / 4) ⟨by linarith [hz.1], by linarith⟩
    have h5 := slideStrand_add_one (-1 / 8 + 7 * z / 4)
    rw [show 4 * (7 / 4 + 7 * z / 4) / 7 = z + 1 by ring, slideLoop_add_one,
      show 7 / 4 + 7 * z / 4 - 7 / 8 = -1 / 8 + 7 * z / 4 + 1 by ring, h5, ← slideTube_one
      (abs_le.2 ⟨by linarith [hz.1], by linarith⟩), slideTube_of_abs_le
      (abs_le.2 ⟨by linarith [hz.1], by linarith⟩) (by linarith) (by linarith)] at h4
    rw [h4, smoothStep_of_le (by norm_num) (by linarith), arcHeight_of_le (by linarith)]
    refine Complex.ext ?_ ?_ <;> simp [outward] <;> ring

/-- The second arc. -/
theorem slideLoop_eq_true {z : ℝ} (hz : z ∈ Icc (3 / 7 : ℝ) (9 / 14)) : slideLoop z =
    slidePlane (RibbonGraphB.squeeze true (turnArc (1 / 4) (1 / 2) true (8 - 14 * z))) := by
  have h1 := smoothStep_nonneg (1 / 3) (2 / 3) (8 - 14 * z)
  have h2 := smoothStep_le_one (1 / 3) (2 / 3) (8 - 14 * z)
  have h3 := arcHeight_le_half (8 - 14 * z)
  rw [slidePlane_squeeze]
  rcases le_total z (4 / 7) with h0 | h0
  · have h4 := slideLoop_arc (σ := 7 * z / 4) ⟨by linarith [hz.1], by linarith⟩
    have h5 : -1 ≤ arcHeight (8 - 14 * z) := by
      rcases le_total (8 - 14 * z) 1 with h | h
      · linarith [arcHeight_nonneg ⟨by linarith, h⟩]
      · rw [arcHeight_of_ge (by linarith)]
        linarith [hz.1]
    have h6 := slideTube_add_one (-7 / 8 - arcHeight (8 - 14 * z) / 8)
      (1 - smoothStep (1 / 3) (2 / 3) (8 - 14 * z) / 2)
    rw [show 4 * (7 * z / 4) / 7 = z by ring, slideArc, if_neg (by linarith [hz.1]),
      show 8 * (1 - 7 * z / 4) = 8 - 14 * z by ring, ← h6, slideTube_of_abs_le
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)] at h4
    rw [h4]
    refine Complex.ext ?_ ?_ <;> simp [outward] <;> ring
  · have h4 := slideLoop_strand (σ := 7 * z / 4) ⟨by linarith, by linarith [hz.2]⟩
    rw [show 4 * (7 * z / 4) / 7 = z by ring, ← slideTube_one
      (abs_le.2 ⟨by linarith, by linarith [hz.2]⟩), slideTube_of_abs_le
      (abs_le.2 ⟨by linarith, by linarith [hz.2]⟩) (by linarith) (by linarith)] at h4
    rw [h4, smoothStep_of_le (by norm_num) (by linarith), arcHeight_of_le (by linarith)]
    refine Complex.ext ?_ ?_ <;> simp [outward] <;> ring

/-- A number between `1 / 4` and `1 / 2` in absolute value has distance at least `1 / 4` from every
integer. -/
theorem le_abs_sub_int {s : ℝ} (h : 1 / 4 ≤ |s|) (h' : |s| ≤ 1 / 2) (k : ℤ) :
    1 / 4 ≤ |s - k| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using h
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    linarith [abs_sub_abs_le_abs_sub (k : ℝ) s, abs_sub_comm (k : ℝ) s]

/-- The first strand before the slide. -/
theorem exists_eq_of_slideStrand {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : slideStrand y = slidePlane q) : q.2.1 = 1 / 4 ∧ ∃ k : ℤ, y = (q.2.2 - 1 / 2) / 4 + k := by
  have h1 := exists_eq_of_line slideStrand_add_one (fun _ h => (slideTube_one h).symm)
    (fun s h h' z hz hz' h3 => slideStrand_notMem (le_abs_sub_int h h')
      ⟨z, ⟨hz'.1, Or.inr ⟨hz'.2, 0, by simpa using hz.trans_lt (by norm_num)⟩⟩, h3.symm⟩) hq h
  exact ⟨by linarith [h1.1], h1.2⟩

/-- The core of the tube meets the box in the vertical line over `3 / 4` only. -/
theorem exists_eq_of_slideTube {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : slideTube (y, 0) = slidePlane q) :
    q.2.1 = 3 / 4 ∧ ∃ k : ℤ, y = (q.2.2 - 1 / 2) / 4 + k := by
  have h1 := exists_eq_of_line (c := fun s => slideTube (s, 0)) (fun s => slideTube_add_one s 0)
    (fun _ _ => rfl) (fun s h h' z hz _ h3 => ?_) hq h
  · exact ⟨by linarith [h1.1], h1.2⟩
  · obtain ⟨-, k, hk⟩ := slideTube_eq_slideTube h3
    have h4 := le_abs_sub_int h h' (-k)
    rw [Int.cast_neg, sub_neg_eq_add, ← hk] at h4
    linarith

/-- The strand before the slide runs straight up the vertical line over `1 / 4`. -/
theorem followsAt_slideStrand (hr : r ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    FollowsAt slideStrand ((r - 1 / 2) / 4 + k) (fun t => (1 / 2, 1 / 4, t)) 1 r := by
  have h := followsAt_line slideStrand_add_one (fun _ h => (slideTube_one h).symm) (by norm_num) hr
    k
  rwa [show (3 / 4 - 1 / 2 : ℝ) = 1 / 4 by norm_num] at h

/-- The core of the tube runs straight up the vertical line over `3 / 4`. -/
theorem followsAt_slideTube (hr : r ∈ Icc (0 : ℝ) 1) (k : ℤ) : FollowsAt
    (fun s => slideTube (s, 0)) ((r - 1 / 2) / 4 + k) (fun t => (1 / 2, 3 / 4, t)) 1 r := by
  have h := followsAt_line (c := fun s => slideTube (s, 0)) (fun s => slideTube_add_one s 0)
    (fun _ _ => rfl) (by norm_num) hr k
  rwa [show (3 / 4 - 0 / 2 : ℝ) = 3 / 4 by norm_num] at h

/-- The two curves before the slide. -/
theorem slideCurves_followsAt : (∀ x ∈ boxCurves false, ∀ r ∈ Icc (0 : ℝ) 1, ∃ i y,
      FollowsAt (slideCurves i) y x.1 x.2 r) ∧
    ∀ i y, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, slideCurves i y = slidePlane q → ∃ x ∈ boxCurves false,
      ∃ r ∈ Icc (0 : ℝ) 1, (x.1 r).2 = q.2 ∧ FollowsAt (slideCurves i) y x.1 x.2 r := by
  constructor
  · rintro x (rfl | rfl) r hr
    exacts [⟨0, _, followsAt_slideStrand hr 0⟩, ⟨1, _, followsAt_slideTube hr 0⟩]
  · refine Fin.forall_fin_two.2 ⟨fun y q hq h => ?_, fun y q hq h => ?_⟩
    · obtain ⟨h1, k, rfl⟩ := exists_eq_of_slideStrand hq h
      exact ⟨_, Or.inl rfl, q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, Prod.ext h1.symm rfl,
        followsAt_slideStrand ⟨hq.1.2.2, hq.2.2.2⟩ k⟩
    · obtain ⟨h1, k, rfl⟩ := exists_eq_of_slideTube hq h
      exact ⟨_, Or.inr rfl, q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, Prod.ext h1.symm rfl,
        followsAt_slideTube ⟨hq.1.2.2, hq.2.2.2⟩ k⟩

/-- The first strand after the slide. -/
theorem followsAt_slideLoop (top : Bool) (hr : r ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    FollowsAt slideLoop ((if top then (8 - r) / 14 else r / 14) + k)
      (RibbonGraphB.squeeze top ∘ turnArc (1 / 4) (1 / 2) top) (if top then -1 else 1) r := by
  cases top
  · refine FollowsAt.add_int ⟨14, by norm_num, ?_⟩ slideLoop_add_one k
    filter_upwards [isOpen_Ioo.mem_nhds (show r / 14 ∈ Ioo (-1 / 14 : ℝ) (1 / 7) from
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)] with z hz
    rw [slideLoop_eq_false (Ioo_subset_Icc_self hz), comp_apply]
    simp only [Bool.false_eq_true, if_false]
    congr 3
    ring
  · refine FollowsAt.add_int ⟨-14, by norm_num, ?_⟩ slideLoop_add_one k
    filter_upwards [isOpen_Ioo.mem_nhds (show (8 - r) / 14 ∈ Ioo (3 / 7 : ℝ) (9 / 14) from
      ⟨by linarith [hr.2], by linarith [hr.1]⟩)] with z hz
    rw [slideLoop_eq_true (Ioo_subset_Icc_self hz), comp_apply]
    simp only [if_true]
    congr 3
    ring

/-- The strand after the slide meets the box at the parameters of the minimum and of the maximum
only. -/
theorem exists_eq_of_slideLoop {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : slideLoop y = slidePlane q) : ∃ top : Bool, ∃ r ∈ Icc (0 : ℝ) 1, ∃ k : ℤ,
      y = (if top then (8 - r) / 14 else r / 14) + k := by
  have hq' : |(q.2.2 - 1 / 2) / 4| ≤ 1 / 8 := by
    have h1 : 0 ≤ q.2.2 := hq.1.2.2
    have h2 : q.2.2 ≤ 1 := hq.2.2.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_le] at hq'
  have h1 : slideLoop (Int.fract y) = slidePlane q := by
    have h2 : Periodic slideLoop 1 := slideLoop_add_one
    rw [← h, Int.fract, ← h2.sub_int_mul_eq ⌊y⌋ (x := y), mul_one]
  have h0 := Int.fract_nonneg y
  have h0' := Int.fract_lt_one y
  have hy := (Int.fract_add_floor y).symm
  generalize Int.fract y = z at *
  have hs := arcHeight_le_half
  by_cases h2 : z ≤ 4 / 7
  · have h3 := slideLoop_arc (σ := 7 * z / 4) ⟨by linarith, by linarith⟩
    rw [show 4 * (7 * z / 4) / 7 = z by ring, h1, slidePlane_eq hq, slideArc] at h3
    by_cases h4 : z ≤ 2 / 7
    · rw [if_pos (by linarith), show 8 * (7 * z / 4) = 14 * z by ring] at h3
      obtain ⟨-, k, hk⟩ := slideTube_eq_slideTube h3
      simp only at hk
      refine ⟨false, 14 * z, ⟨by linarith, ?_⟩, ⌊y⌋, ?_⟩
      · by_contra! h5
        have h6 := arcHeight_of_ge (s := 14 * z) (by linarith)
        rw [h6] at hk
        have h7 : (-1 : ℝ) < k := by linarith [hq'.2]
        have h8 : (k : ℝ) < 0 := by linarith [hq'.1]
        have h7' : -1 < k := by exact_mod_cast h7
        have h8' : k < 0 := by exact_mod_cast h8
        omega
      · simp only [Bool.false_eq_true, if_false]
        linarith
    · rw [if_neg (by linarith), show 8 * (1 - 7 * z / 4) = 8 - 14 * z by ring] at h3
      obtain ⟨-, k, hk⟩ := slideTube_eq_slideTube h3
      simp only at hk
      refine ⟨true, 8 - 14 * z, ⟨by linarith, ?_⟩, ⌊y⌋, ?_⟩
      · by_contra! h5
        have h6 := arcHeight_of_ge (s := 8 - 14 * z) (by linarith)
        rw [h6] at hk
        have h7 : (-1 : ℝ) < k := by linarith [hq'.2]
        have h8 : (k : ℝ) < 0 := by linarith [hq'.1]
        have h7' : -1 < k := by exact_mod_cast h7
        have h8' : k < 0 := by exact_mod_cast h8
        omega
      · simp only [if_true]
        linarith
  · have h3 := slideLoop_strand (σ := 7 * z / 4) ⟨by linarith, by linarith⟩
    rw [show 4 * (7 * z / 4) / 7 = z by ring, h1] at h3
    obtain ⟨-, k, hk⟩ := exists_eq_of_slideStrand hq h3.symm
    have h7 : (0 : ℝ) < k := by linarith [hq'.2]
    have h8 : (k : ℝ) < 1 := by linarith [hq'.1]
    have h7' : 0 < k := by exact_mod_cast h7
    have h8' : k < 1 := by exact_mod_cast h8
    omega

/-- Where a plane curve runs along a curve of the box, its point is the point of that curve. -/
theorem FollowsAt.snd_eq {c : ℝ → ℂ} (h : FollowsAt c y γ σ r) {q : ℝ × ℝ × ℝ}
    (hy : c y = slidePlane q) : (γ r).2 = q.2 := by
  obtain ⟨m, -, h⟩ := h
  have h1 := h.self_of_nhds
  rw [hy, sub_self, mul_zero, add_zero] at h1
  have h2 : q.2.1 - 1 / 2 = (γ r).2.1 - 1 / 2 := congrArg Complex.re h1
  have h3 : 11 / 20 * (q.2.2 - 1 / 2) = 11 / 20 * ((γ r).2.2 - 1 / 2) := congrArg Complex.im h1
  exact Prod.ext (by linarith) (by linarith)

/-- The two curves after the slide. -/
theorem slidCurves_followsAt : (∀ x ∈ boxCurves true, ∀ r ∈ Icc (0 : ℝ) 1, ∃ i y,
      FollowsAt (slidCurves i) y x.1 x.2 r) ∧
    ∀ i y, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, slidCurves i y = slidePlane q → ∃ x ∈ boxCurves true,
      ∃ r ∈ Icc (0 : ℝ) 1, (x.1 r).2 = q.2 ∧ FollowsAt (slidCurves i) y x.1 x.2 r := by
  constructor
  · rintro x (rfl | rfl | rfl) r hr
    exacts [⟨0, _, followsAt_slideLoop false hr 0⟩, ⟨0, _, followsAt_slideLoop true hr 0⟩,
      ⟨1, _, followsAt_slideTube hr 0⟩]
  · refine Fin.forall_fin_two.2 ⟨fun y q hq h => ?_, fun y q hq h => ?_⟩
    · obtain ⟨top, r, hr, k, rfl⟩ := exists_eq_of_slideLoop hq h
      have h1 := followsAt_slideLoop top hr k
      refine ⟨(_, _), ?_, r, hr, h1.snd_eq h, h1⟩
      cases top
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · obtain ⟨h1, k, rfl⟩ := exists_eq_of_slideTube hq h
      exact ⟨_, Or.inr (Or.inr rfl), q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, Prod.ext h1.symm rfl,
        followsAt_slideTube ⟨hq.1.2.2, hq.2.2.2⟩ k⟩

/-- **The picture before a handle slide** shows two vertical strands in the box. -/
theorem showsCurves_slideCurves (hg : IsBandGerm (𝓡 3) (slideBands S slideCurves)) (X : C)
    (u : AttachingMap → Bool → Arrow C) :
    ShowsCurves (toCube V.height ∘ slidePoint S.centre S.scale) false X
      (V.picture (cutRadius fun _ => S.radius) (slideBands S slideCurves) X u) :=
  showsCurves_slideBands S hg (Fin.forall_fin_two.2 ⟨slideStrand_mem, fun _ => slideTube_mem _⟩)
    slideCurves_followsAt.1 slideCurves_followsAt.2 X u

/-- **The picture after a handle slide** shows a maximum, a minimum and a vertical strand in the
box. -/
theorem showsCurves_slidCurves (hg : IsBandGerm (𝓡 3) (slideBands S slidCurves)) (X : C)
    (u : AttachingMap → Bool → Arrow C) :
    ShowsCurves (toCube V.height ∘ slidePoint S.centre S.scale) true X
      (V.picture (cutRadius fun _ => S.radius) (slideBands S slidCurves) X u) :=
  showsCurves_slideBands S hg (Fin.forall_fin_two.2 ⟨slideLoop_mem, fun _ => slideTube_mem _⟩)
    slidCurves_followsAt.1 slidCurves_followsAt.2 X u

end FurtherNotions.KirbySlide

end
