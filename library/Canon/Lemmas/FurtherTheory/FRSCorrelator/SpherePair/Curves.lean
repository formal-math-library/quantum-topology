/-
The ribbons of the round sphere with two bulk insertions, as curves over the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkLift
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Sketch
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.PlaneDrawing

/-!
# The ribbons of the sphere with two bulk insertions

Over the plane the drawing has the ribbons and rectangles of `DefectTQFT.FRS.SphereSketch`; but
the columns come from the poles of the double straight down, framed as the marks, before they turn
to their slots.

## Main definitions

* `FurtherTheory.FRSCorrelator.ribbonCurve`, `FurtherTheory.FRSCorrelator.ribbonNormal`: the
  ribbons, by height, place and level, and their framings.

## Main results

* `FurtherTheory.FRSCorrelator.ribbonCurve_injective`: the ribbons do not meet.
* `FurtherTheory.FRSCorrelator.ribbonCurve_mem_rect`: they meet the rectangles at their ends.
-/

open Set Filter RibbonGraphB Real
open DefectTQFT.FRS DefectTQFT.FRS.SphereSketch DefectTQFT.FRS.BulkPiece
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSCorrelator

/-- The level of a ribbon of the slice at a time. -/
def risen (x : Ribbon) (s : ℝ) : ℝ :=
  x.ends.1 + (x.ends.2 - x.ends.1) * s

/-- **The ribbons**: a column falls from the pole of the double and then moves to its slot, the
others rise in the slice. -/
def ribbonCurve : Ribbon → ℝ → ℝ × ℝ × ℝ
  | .column b above, s => (side above * (1 - s) ^ 2, slot above * progress s,
      poleLevel b + scale * progress s)
  | x, s => (0, x.place (risen x s), risen x s)

/-- **The framings**: that of a column turns from the framing of the mark to the height. -/
def ribbonNormal : Ribbon → ℝ → ℝ × ℝ × ℝ
  | .column _ above, s => (smoothTransition (2 * s - 1),
      (1 - smoothTransition (2 * s - 1)) * (markDir above).1,
      (1 - smoothTransition (6 * s - 1)) * (markDir above).2)
  | _, _ => (1, 0, 0)

theorem ribbonCurve_slice {x : Ribbon} (hx : ∀ b a, x ≠ .column b a) (s : ℝ) :
    ribbonCurve x s = (0, x.place (risen x s), risen x s) := by
  rcases x with ⟨b, a⟩ | b | b | b
  exacts [absurd rfl (hx b a), rfl, rfl, rfl]

theorem ribbonNormal_slice {x : Ribbon} (hx : ∀ b a, x ≠ .column b a) (s : ℝ) :
    ribbonNormal x s = (1, 0, 0) := by
  rcases x with ⟨b, a⟩ | b | b | b
  exacts [absurd rfl (hx b a), rfl, rfl, rfl]

theorem contDiff_risen (x : Ribbon) : ContDiff ℝ ∞ (risen x) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem contDiff_ribbonCurve (x : Ribbon) : ContDiff ℝ ∞ (ribbonCurve x) := by
  by_cases hx : ∀ b a, x ≠ .column b a
  · rw [funext (ribbonCurve_slice hx)]
    exact contDiff_const.prodMk ((x.contDiff_place.comp (contDiff_risen x)).prodMk
      (contDiff_risen x))
  · push Not at hx
    obtain ⟨b, a, rfl⟩ := hx
    exact (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)).prodMk
      ((contDiff_const.mul contDiff_progress).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_progress)))

theorem contDiff_ribbonNormal (x : Ribbon) : ContDiff ℝ ∞ (ribbonNormal x) := by
  have h : ∀ a c : ℝ, ContDiff ℝ ∞ fun s => smoothTransition (a * s - c) := fun a c =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  by_cases hx : ∀ b a, x ≠ .column b a
  · rw [funext (ribbonNormal_slice hx)]
    exact contDiff_const
  · push Not at hx
    obtain ⟨b, a, rfl⟩ := hx
    exact (h 2 1).prodMk (((contDiff_const.sub (h 2 1)).mul contDiff_const).prodMk
      ((contDiff_const.sub (h 6 1)).mul contDiff_const))

theorem side_mul_self (above : Bool) : side above * side above = 1 := by
  cases above <;> norm_num [side]

theorem risen_mem (x : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    risen x s ∈ Icc x.ends.1 x.ends.2 := by
  have h := x.ends_lt
  constructor <;> simp only [risen] <;> nlinarith [hs.1, hs.2]

theorem risen_injective (x : Ribbon) : Function.Injective (risen x) := fun _ _ h =>
  mul_left_cancel₀ (sub_ne_zero.2 x.ends_lt.ne') (add_left_cancel h)

theorem progress_one : progress 1 = 1 :=
  progress_of_ge (by norm_num)

/-- A column reaches the slice only at its slot. -/
theorem eq_one_of_height {b above : Bool} {s : ℝ}
    (h : (ribbonCurve (.column b above) s).1 = 0) : s = 1 := by
  have h0 : side above ≠ 0 := fun e => by simpa [e] using side_mul_self above
  have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left h0)
  linarith

theorem ribbonCurve_one (b above : Bool) : ribbonCurve (.column b above) 1 =
    (0, columnPlace b above (poleLevel b + scale), poleLevel b + scale) := by
  simp only [ribbonCurve, progress_one, columnPlace_end]
  norm_num [slot]

/-- **The ribbons do not meet.** -/
theorem ribbonCurve_injective {x x' : Ribbon} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : ribbonCurve x s = ribbonCurve x' s') : x = x' ∧ s = s' := by
  have key : ∀ {b a y t t'}, (∀ b a, y ≠ .column b a) → t' ∈ Icc (0 : ℝ) 1 →
      ribbonCurve (.column b a) t ≠ ribbonCurve y t' := by
    intro b a y t t' hy ht' e
    obtain rfl := eq_one_of_height (e ▸ congrArg Prod.fst (ribbonCurve_slice hy t'))
    rw [ribbonCurve_one, ribbonCurve_slice hy] at e
    obtain ⟨-, e1, e2⟩ := by simpa only [Prod.mk.injEq] using e
    exact Ribbon.end_ne_slice b a y hy (e2 ▸ risen_mem y ht') (by rw [e1, e2])
  by_cases hx : ∀ b a, x ≠ .column b a <;> by_cases hx' : ∀ b a, x' ≠ .column b a
  · rw [ribbonCurve_slice hx, ribbonCurve_slice hx'] at h
    obtain ⟨-, h1, h2⟩ := by simpa only [Prod.mk.injEq] using h
    obtain rfl := Ribbon.slice_apart x x' hx hx' (risen_mem x hs) (h2 ▸ risen_mem x' hs')
      (h1.trans (by rw [h2]))
    exact ⟨rfl, risen_injective x h2⟩
  · push Not at hx'
    obtain ⟨b, a, rfl⟩ := hx'
    exact absurd h.symm (key hx hs)
  · push Not at hx
    obtain ⟨b, a, rfl⟩ := hx
    exact absurd h (key hx' hs')
  · push Not at hx hx'
    obtain ⟨b, a, rfl⟩ := hx
    obtain ⟨b', a', rfl⟩ := hx'
    simp only [ribbonCurve, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hε := scale_pos
    by_cases haa : a = a'
    · subst haa
      have h0 : side a ≠ 0 := fun e => by simpa [e] using side_mul_self a
      obtain rfl : s = s' := by
        have := (pow_left_inj₀ (sub_nonneg.2 hs.2) (sub_nonneg.2 hs'.2) two_ne_zero).1
          (mul_left_cancel₀ h0 h1)
        linarith
      refine ⟨?_, rfl⟩
      cases b <;> cases b' <;> first | rfl | norm_num [poleLevel] at h3
    · exfalso
      have h0 : (1 - s) ^ 2 = 0 ∧ (1 - s') ^ 2 = 0 := by
        have := sq_nonneg (1 - s)
        have := sq_nonneg (1 - s')
        cases a <;> cases a' <;> first
          | exact absurd rfl haa
          | (simp only [side, Bool.false_eq_true, if_false, if_true] at h1
             constructor <;> linarith)
      obtain rfl : s = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h0.1]
      obtain rfl : s' = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h0.2]
      rw [progress_one] at h2
      cases a <;> cases a' <;> first
        | exact haa rfl
        | (simp only [slot, Bool.false_eq_true, if_false, if_true] at h2
           linarith)

/-- **The ribbons meet the rectangles at their ends only.** -/
theorem ribbonCurve_mem_rect {x : Ribbon} {c : Rect} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc c.sides.1.1 c.sides.1.2 ×ˢ Icc c.sides.2.1 c.sides.2.2)
    (h : ribbonCurve x s = (0, q)) :
    (x ∈ c.below ∧ s = 1 ∧ q.2 = c.sides.2.1) ∨ (x ∈ c.above ∧ s = 0 ∧ q.2 = c.sides.2.2) := by
  by_cases hx : ∀ b a, x ≠ .column b a
  · rw [ribbonCurve_slice hx] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases Rect.avoid x c (risen_mem x hs) hq.2 hq.1 with ⟨hm, he⟩ | ⟨hm, he⟩
    · refine .inl ⟨hm, risen_injective x (he.trans (by simp [risen])), ?_⟩
      exact he.trans (c.finish_below x hm).1
    · refine .inr ⟨hm, risen_injective x (he.trans (by simp [risen])), ?_⟩
      exact he.trans (c.start_above x hm).1
  · push Not at hx
    obtain ⟨b, a, rfl⟩ := hx
    obtain rfl := eq_one_of_height (congrArg Prod.fst h)
    rw [ribbonCurve_one] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    have hend : (Ribbon.column b a).ends.2 = poleLevel b + scale := by cases a <;> rfl
    rcases Rect.avoid (.column b a) c ⟨hend ▸ (Ribbon.column b a).ends_lt.le, hend.ge⟩ hq.2 hq.1
      with ⟨hm, he⟩ | ⟨hm, he⟩
    · exact .inl ⟨hm, rfl, hend.symm.trans (c.finish_below _ hm).1⟩
    · have := (Ribbon.column b a).ends_lt
      rw [← he, hend] at this
      exact absurd this (lt_irrefl _)

/-- The ribbons stay near the origin. -/
theorem ribbonCurve_mem (x : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (ribbonCurve x s).2 ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  have hε : scale = 1 / 100 := rfl
  by_cases hx : ∀ b a, x ≠ .column b a
  · rw [ribbonCurve_slice hx]
    have h1 := x.place_mem (risen_mem x hs)
    have h2 := risen_mem x hs
    refine ⟨⟨h1.1, by linarith [h1.2]⟩, ?_⟩
    rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Ribbon.ends, poleLevel, hε] at h2 ⊢ <;> constructor <;> linarith
  · push Not at hx
    obtain ⟨b, a, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := progress_mem hs
    refine ⟨?_, ?_⟩
    · cases a <;> norm_num [ribbonCurve, slot, hε] <;> constructor <;> linarith
    · cases b <;> norm_num [ribbonCurve, poleLevel, hε] <;> constructor <;> linarith

/-! ### Velocities -/

theorem deriv_progress_of_le {s : ℝ} (h : s ≤ 1 / 3) : deriv progress s = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by
    rw [progress_of_le h]
    rcases le_total t (1 / 3) with ht | ht
    · exact (progress_of_le ht).ge
    · exact mul_nonneg (by linarith) (smoothTransition.nonneg _))

theorem deriv_ribbonCurve_slice {x : Ribbon} (hx : ∀ b a, x ≠ .column b a) (s : ℝ) :
    deriv (ribbonCurve x) s =
      (0, deriv x.place (risen x s) * (x.ends.2 - x.ends.1), x.ends.2 - x.ends.1) := by
  have h : HasDerivAt (risen x) (x.ends.2 - x.ends.1) s :=
    (((hasDerivAt_id s).const_mul _).const_add _).congr_deriv (mul_one _)
  rw [funext (ribbonCurve_slice hx)]
  exact ((hasDerivAt_const s (0 : ℝ)).prodMk
    (((x.contDiff_place.differentiable (by simp) _).hasDerivAt.comp s h).prodMk h)).deriv

theorem deriv_ribbonCurve_column (b a : Bool) (s : ℝ) :
    deriv (ribbonCurve (.column b a)) s =
      (-(2 * side a * (1 - s)), slot a * deriv progress s, scale * deriv progress s) := by
  have h := hasDerivAt_progress s
  have h1 : HasDerivAt (fun s : ℝ => side a * (1 - s) ^ 2) (-(2 * side a * (1 - s))) s :=
    ((((hasDerivAt_id s).const_sub 1).pow 2).const_mul (side a)).congr_deriv (by simp; ring)
  exact (h1.prodMk ((h.const_mul (slot a)).prodMk ((h.const_mul scale).const_add
    (poleLevel b)))).deriv

/-- **The ribbons are regular and their framings nowhere tangent to them.** -/
theorem independent_ribbon (x : Ribbon) (s : ℝ) :
    LinearIndependent ℝ ![deriv (ribbonCurve x) s, ribbonNormal x s] := by
  refine LinearIndependent.pair_iff.2 fun p q e => ?_
  by_cases hx : ∀ b a, x ≠ .column b a
  · rw [deriv_ribbonCurve_slice hx, ribbonNormal_slice hx] at e
    have h1 : p * 0 + q * 1 = 0 := congrArg Prod.fst e
    have h2 : p * (x.ends.2 - x.ends.1) + q * 0 = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) e
    have := x.ends_lt
    exact ⟨(mul_eq_zero.1 (by linarith : p * (x.ends.2 - x.ends.1) = 0)).resolve_right
      (by linarith), by linarith⟩
  push Not at hx
  obtain ⟨b, a, rfl⟩ := hx
  rw [deriv_ribbonCurve_column] at e
  have h1 : p * -(2 * side a * (1 - s)) + q * smoothTransition (2 * s - 1) = 0 :=
    congrArg Prod.fst e
  have h2 : p * (slot a * deriv progress s) +
      q * ((1 - smoothTransition (2 * s - 1)) * (side a / 2)) = 0 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e
  have h3 : p * (scale * deriv progress s) +
      q * ((1 - smoothTransition (6 * s - 1)) * (side a / 2 * tilt)) = 0 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) e
  have h0 : side a ≠ 0 := fun e => by simpa [e] using side_mul_self a
  rcases le_or_gt s (1 / 3) with hs | hs
  · rw [smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)] at h1 h2
    rw [deriv_progress_of_le hs] at h2
    obtain rfl : q = 0 := by simpa [h0] using h2
    exact ⟨(mul_eq_zero.1 (by linarith : p * (2 * side a * (1 - s)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero h0) (by linarith)), rfl⟩
  · rw [smoothTransition.one_of_one_le (show 1 ≤ 6 * s - 1 by linarith), sub_self, zero_mul,
      mul_zero, add_zero] at h3
    obtain rfl : p = 0 := (mul_eq_zero.1 h3).resolve_right
      (mul_ne_zero scale_pos.ne' (deriv_progress_pos hs).ne')
    refine ⟨rfl, ?_⟩
    by_contra hq
    have h4 : smoothTransition (2 * s - 1) = 0 := by simpa [hq] using h1
    rw [h4] at h2
    simp [hq, h0] at h2

/-! ### The rectangles -/

/-- The affine square on a rectangle. -/
def rectSquare (c : Rect) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * q.1, c.sides.2.1 + (c.sides.2.2 - c.sides.2.1) * q.2)

theorem contDiff_rectSquare (c : Rect) : ContDiff ℝ ∞ (rectSquare c) := by
  unfold rectSquare
  fun_prop

theorem fderiv_rectSquare (c : Rect) (q v : ℝ × ℝ) :
    fderiv ℝ (rectSquare c) q v =
      ((c.sides.1.2 - c.sides.1.1) * v.1, (c.sides.2.2 - c.sides.2.1) * v.2) := by
  have h : HasFDerivAt (rectSquare c)
      (((c.sides.1.2 - c.sides.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((c.sides.2.2 - c.sides.2.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul _).const_add _).prodMk
      ((hasFDerivAt_snd.const_mul _).const_add _)
  rw [h.fderiv]
  rfl

theorem rectSquare_mem (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    rectSquare c q ∈ Icc c.sides.1.1 c.sides.1.2 ×ˢ Icc c.sides.2.1 c.sides.2.2 := by
  obtain ⟨-, h1, -, h2⟩ := c.sides_mem
  obtain ⟨⟨a, b⟩, a', b'⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [rectSquare] <;> nlinarith

/-- The rectangles lie near the origin. -/
theorem rectSquare_near (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    rectSquare c q ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨h1, h2⟩ := rectSquare_mem c hq
  obtain ⟨h3, -, h4, -⟩ := c.sides_mem
  refine ⟨⟨h3.trans_le h1.1, by linarith [h1.2]⟩, ?_⟩
  have h : -10 < c.sides.2.1 ∧ c.sides.2.2 < 10 := by
    rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> norm_num [Rect.sides, poleLevel, hε]
  exact ⟨h.1.trans_le h2.1, h2.2.trans_lt h.2⟩

theorem rectSquare_injective (c : Rect) : Function.Injective (rectSquare c) := fun q q' h => by
  obtain ⟨-, h1, -, h2⟩ := c.sides_mem
  simp only [rectSquare, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero] at h
  exact Prod.ext (h.1.resolve_right h1.ne') (h.2.resolve_right h2.ne')

/-- **A ribbon leaves or enters its rectangle in the slice**, across the base, framed upwards. -/
theorem ribbon_at_base {c : Rect} {x : Ribbon} {top : Bool} (hx : x ∈ cond top c.above c.below)
    (hc : ∀ u, c ≠ .cap u) :
    ribbonCurve x (RibbonGraphB.level !top) = (0, x.place (cond top c.sides.2.2 c.sides.2.1),
        cond top c.sides.2.2 c.sides.2.1) ∧
      (∃ v w : ℝ, 0 < w ∧ deriv (ribbonCurve x) (RibbonGraphB.level !top) = (0, v, w)) ∧
      ribbonNormal x (RibbonGraphB.level !top) = (1, 0, 0) := by
  by_cases hx' : ∀ b a, x ≠ .column b a
  · rw [ribbonCurve_slice hx', ribbonNormal_slice hx', deriv_ribbonCurve_slice hx']
    have hr : risen x (RibbonGraphB.level !top) = cond top c.sides.2.2 c.sides.2.1 := by
      cases top
      · exact Eq.trans (by simp [risen, RibbonGraphB.level]) (c.finish_below x hx).1
      · exact Eq.trans (by simp [risen, RibbonGraphB.level]) (c.start_above x hx).1
    rw [hr]
    exact ⟨rfl, ⟨_, _, sub_pos.2 x.ends_lt, rfl⟩, rfl⟩
  push Not at hx'
  obtain ⟨b, a, rfl⟩ := hx'
  have hend : (Ribbon.column b a).ends.2 = poleLevel b + scale := by cases a <;> rfl
  obtain rfl : top = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    subst h
    rcases c with u | u | u | u
    · exact hc u rfl
    all_goals simp [Rect.above] at hx
  refine ⟨?_, ⟨slot a, scale, scale_pos, ?_⟩, ?_⟩
  · show ribbonCurve (.column b a) 1 = (0, columnPlace b a c.sides.2.1, c.sides.2.1)
    rw [ribbonCurve_one, ← (c.finish_below _ hx).1, hend]
  · show deriv (ribbonCurve (.column b a)) 1 = _
    rw [deriv_ribbonCurve_column, deriv_progress_of_ge (by norm_num)]
    simp
  · show (smoothTransition (2 * 1 - 1), (1 - smoothTransition (2 * 1 - 1)) * _,
      (1 - smoothTransition (6 * 1 - 1)) * _) = _
    rw [smoothTransition.one_of_one_le (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
    simp

end FurtherTheory.FRSCorrelator

end
