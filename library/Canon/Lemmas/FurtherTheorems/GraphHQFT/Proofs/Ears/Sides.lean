/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimCurves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Body
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Page

/-!
# The two sides of the strips of a graph

The boxes of the coupons and the arcs of a graph stick out on both sides of its strips.  The side
of a triangle of a slot from the bottom to the left end of the slit is above the strips, the one
from the right end to the top below them.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.side`: the points of the body above or below the strips.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.disjoint_side`: no point is on both sides.
* `FurtherTheorems.GraphHQFT.CutGraph.cellFace_mem_side_true`, `cellFace_mem_side_false`: the sides of
  the triangles of a slot.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.side_erase_subset`: the graph without one coupon.
-/

open Set RibbonGraphB Complex
open FieldTheoryResults FieldTheoryResults.CutExterior
open FieldTheoryResults.PinchCollar (Segment)
open FieldTheoryResults.SurgeryHQFT (box)
open DefectTQFT.TetraSystem (edgeCurve)
open DefectTQFT.SurgeryHQFT.OpenBook hiding box level
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position slitDir opened push peak mid frame)
open FurtherProofs.HQFTComparison (mul_im_localPush_pos mul_im_squared_pos)
open scoped unitInterval Real

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-! ### The sides of the triangles on the page -/

/-- **The edge from the right end of a slit to the top runs above the slots.** -/
theorem im_rowPath_top {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : I) :
    0 < (rowPath w (.inl (k, true)) 1 2 t : ℂ).im := by
  show 0 < (((bookSchedule w).tri 0 _ (edgeCurve 1 2 t) : page n) : ℂ).im
  rw [coe_tri_zero_edgeCurve]
  have e₀ : row (.inl (k, true)) (turnover (rowClockwise (.inl (k, true))) 1) =
      Vertex.rightEnd k := by simp [row, rowClockwise, turnover]
  have e₁ : row (.inl (k, true)) (turnover (rowClockwise (.inl (k, true))) 2) =
      (Vertex.top : Vertex n) := by simp [row, rowClockwise, turnover]
  rw [e₀, e₁]
  set z := (1 - (t : ℝ)) • position (slotCentres n) (.rightEnd k) +
    (t : ℝ) • position (slotCentres n) .top
  have hp : (1000 : ℝ) * ((n : ℝ) + 1) = peak n := rfl
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk₀ := (k.val.cast_nonneg : (0 : ℝ) ≤ (k.val : ℝ))
  have hre : z.re = (1 - (t : ℝ)) * (k.val + 9999 / 200020) + (t : ℝ) * mid n := by
    simp only [z, Complex.add_re, Complex.smul_re, smul_eq_mul, position, slotCentres,
      Complex.natCast_re, slitDir]
    ring
  have him : z.im = (1 - (t : ℝ)) * (200 / 200020) + (t : ℝ) * peak n := by
    simp only [z, Complex.add_im, Complex.smul_im, smul_eq_mul, position, slotCentres,
      Complex.natCast_im, slitDir]
    ring
  obtain ⟨ht₀, ht₁⟩ := t.2
  have hpos : 0 < z.im := by
    rw [him]
    nlinarith
  suffices h : z.im ≤
      (push (slotCentres n) (Model.side (rowStage n) (number n (.inl (k, true)))) z).im by
    obtain ⟨c, e, hc⟩ := exists_im_straighten (n := n) (push (slotCentres n)
      (Model.side (rowStage n) (number n (.inl (k, true)))) z)
    rw [e]
    exact mul_pos (hc (by linarith)) (by linarith)
  have hdir : (Complex.I * slitDir).im = 9999 / 10001 := by simp [slitDir]
  simp only [push, Complex.add_im, Complex.im_sum, Complex.smul_im, hdir, smul_eq_mul]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (sub_nonneg.2 ?_) (by norm_num)
  set o := frame (slotCentres n j) z
  rcases le_or_gt (1 / 10) ‖o‖ with hfar | hnear
  · exact (Model.opened_of_far _ hfar).ge
  rw [Model.norm_frame] at hnear
  have hzre := abs_le.1 ((Complex.abs_re_le_norm _).trans hnear.le)
  have hzim := abs_le.1 ((Complex.abs_im_le_norm _).trans hnear.le)
  simp only [Complex.sub_re, Complex.sub_im, slotCentres, Complex.natCast_re,
    Complex.natCast_im, sub_zero] at hzre hzim
  have hsmall : (t : ℝ) * ((n : ℝ) + 1) ≤ 1 / 9000 := by
    rw [him, ← hp] at hzim
    nlinarith
  have hmid : |mid n - k.val| ≤ (n : ℝ) := by
    rw [abs_le]; unfold mid; constructor <;> linarith
  obtain rfl : j = k := by
    by_contra hne
    have : (1 : ℝ) ≤ |(j.val : ℝ) - k.val| := by
      have := one_le_norm_natCast_sub fun e : j.val = k.val => hne (Fin.ext e)
      rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at this
    rw [hre] at hzre
    have h₁ := abs_le.1 hmid
    rcases le_abs.1 this with h | h <;> nlinarith
  have hoim : o.im = (t : ℝ) * (peak n * 9999 - (mid n - j.val) * 200) / 10001 := by
    simp [o, frame, slotCentres, Complex.div_im, Complex.normSq_apply, slitDir, hre, him]
    ring
  rcases ht₀.eq_or_lt with h1 | h1
  · have e : o = ((1 / 20 : ℝ) : ℂ) := by
      simp only [o, z, ← h1, sub_zero, zero_smul, one_smul, add_zero]
      simp [position, slotCentres, frame, Complex.real_smul]
      exact mul_div_cancel_right₀ _ Model.slitDir_ne_zero
    have hch : Model.chord (1 / 20) = 0 := by
      rw [Model.chord, Real.sqrt_eq_zero']; norm_num
    rw [e]
    cases Model.side (rowStage n) (number n (.inl (j, true))) j <;>
      simp [opened, Model.rise_zero] <;> linarith
  · have ho : 0 < o.im := by
      rw [hoim]
      refine div_pos (mul_pos h1 ?_) (by norm_num)
      have h₁ := abs_le.1 hmid
      rw [← hp]
      linarith
    rw [opened, if_pos (Or.inl ho)]
    have hr := Model.chord_le_rise o.re o.im
    have hc := Model.closed_rise o.re o.im
    rw [max_eq_right ho.le] at hc
    have hle : Model.closed ⟨o.re, Model.rise o.re o.im⟩ ≤ Model.rise o.re o.im :=
      mul_le_of_le_one_left ((Model.chord_nonneg _).trans hr) (Real.smoothTransition.le_one _)
    linarith

/-- **The side from the right end of a slit to the top is on the other side.** -/
theorem im_stdFace_top {r : ℕ} (hr : 0 < r) (j : Fin r) (s : I) :
    0 < (stdFace hr (cellTriangle j 1) (edgeCurve 1 2 s) : ℂ).im := by
  set S := wholeSegment hr
  set y : page r := (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
    (cellTriangle j 1 : Fin (4 * (r + 1))) (edgeCurve 1 2 s)
  have hy : 0 < (y : ℂ).im := by
    have e : y = (bookSchedule ([] : List (Fin (r - 1) × Bool))).tri 0
        (number r (.inl (j, true))) (edgeCurve 1 2 s) :=
      congrFun (congrArg DFunLike.coe (turnedLayering_of_notGap _ fun g c e => by
        have := (number r).injective e
        cases c <;> simp [cellIndex] at this).1) _
    rw [e]
    exact im_rowPath_top ([] : List (Fin (r - 1) × Bool)) j s
  have hf : 0 < (Model.flatten r y).im := by
    by_contra! h
    obtain ⟨c, e, hc⟩ := exists_im_straighten (n := r) (Model.flatten r y)
    rw [Model.straighten_flatten] at e
    rcases h.eq_or_lt with h | h
    · rw [h, mul_zero] at e
      linarith
    · nlinarith [hc h.ne]
  obtain ⟨h₀, h₁⟩ := S.core_mem
  have hfac := (PinchCollar.radialFactor_mem S.isSize_rect S.isSize_gauge
    (fun _ => S.gauge_lt_rect) h₀ h₁ (S.coord y) (s := 1) ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨c, e, hc⟩ := exists_im_straighten (n := r) ((S.centre : ℂ) +
    PinchCollar.radialPush S.core S.rect S.gauge 1 (S.coord y))
  have key : 0 < ((S.centre : ℂ) +
      PinchCollar.radialPush S.core S.rect S.gauge 1 (S.coord y)).im := by
    simp only [PinchCollar.radialPush, Segment.coord, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.smul_im, smul_eq_mul, Complex.sub_im, sub_zero]
    exact mul_pos hfac hf
  show 0 < (Model.straighten r _).im
  rw [e]
  exact mul_pos (hc key.ne') key

theorem edgeCurve_apply {n : ℕ} (a b : Fin n) (t : I) (i : Fin n) :
    edgeCurve a b t i = (1 - t : ℝ) * (if a = i then 1 else 0) + t * if b = i then 1 else 0 := by
  have h := congrArg Complex.re (sum_edgeCurve (fun l => if l = i then 1 else 0) a b t)
  simpa [apply_ite Complex.re] using h

/-- The angle zero is the side from the bottom to the left end of the slit. -/
theorem ring_leg (s : I) : ring 2 (edgeCurve 0 1 s) = (1, unitInterval.symm s) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [ring, ringAngle, ringWeight, edgeCurve_apply]
  · simp [ring, ringHeight, ringWeight, edgeCurve_apply]

/-- The half turn is the side from the right end of the slit to the top. -/
theorem ring_top (s : I) : ring 1 (edgeCurve 1 2 s) = (-1, s) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact Circle.ext (by simp [ring, ringAngle, ringWeight, ringSign, edgeCurve_apply])
  · simp [ring, ringHeight, ringWeight, edgeCurve_apply]

/-- The narrowing keeps the sides of the middle. -/
theorem exists_im_narrowed {r : ℕ} {z : ℂ}
    (h : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    ∃ c > 0, (narrowed r z).im = c * z.im := by
  by_cases hn : ∀ j : Fin r, 1 / 16 < ‖z - (j : ℕ)‖
  · exact ⟨1, one_pos, by rw [narrowed_of_far hn, one_mul]⟩
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  exact ⟨narrowScale (z - (j : ℕ)), div_pos (by linarith [h j]) (by linarith [h j]), by
    simp [narrowed_of_near hj]⟩

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The points of the body on one side of the strips: above, `z > 0`, or below, `z < 0`. -/
def side (up : Bool) : Set W.W :=
  {x | ∃ p ∈ box, cond up (0 < p.2.2) (p.2.2 < 0) ∧
    ((∃ c, Γ.coupon c p = x) ∨ ∃ a i, Γ.arc a i p = x)}

/-- No point is on both sides. -/
theorem disjoint_side : Disjoint (Γ.side true) (Γ.side false) := by
  rw [disjoint_left]
  rintro x ⟨p, hp, hz, h⟩ ⟨q, hq, hz', h'⟩
  suffices H : p.2.2 = q.2.2 by
    simp only [cond_true, cond_false] at hz hz'
    linarith
  have key : ∀ {a i c} {p q : ℝ × ℝ × ℝ}, p ∈ box → q ∈ box → Γ.arc a i p = Γ.coupon c q →
      p.2.2 = q.2.2 := fun {a i c p q} hp hq e => by
    obtain ⟨j, rfl, hj⟩ := exists_port_eq hp hq e
    have hb : (p.1, level j, p.2.2) ∈ box := ⟨hp.1, by cases j <;> simp [level], hp.2.2⟩
    exact congrArg (fun p => p.2.2) ((Γ.isThick_coupon _).injOn_box (Γ.portPlace_mem_box _ hb) hq
      (hj.symm.trans e))
  rcases h with ⟨c, rfl⟩ | ⟨a, i, rfl⟩ <;> rcases h' with ⟨c', h'⟩ | ⟨a', i', h'⟩
  · obtain rfl : c = c' := by_contra fun hc =>
      (Γ.coupon_disjoint c c' hc).ne_of_mem ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h'.symm
    rw [(Γ.isThick_coupon c).injOn_box hp hq h'.symm]
  · exact (key hq hp h').symm
  · exact key hp hq h'.symm
  · obtain rfl : a = a' := by_contra fun hc =>
      (Γ.arc_disjoint a a' i i' hc).ne_of_mem ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h'.symm
    obtain h : Γ.arc a i = Γ.arc a i' := by
      by_cases hi : i = i'
      · rw [hi]
      by_cases ha : a ∈ Γ.cut
      · have hd := Γ.cut_disjoint a ha
        cases i <;> cases i'
        exacts [rfl, (hd.ne_of_mem ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h'.symm).elim,
          (hd.ne_of_mem ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ h').elim, rfl]
      · have := Γ.arc_eq a ha
        cases i <;> cases i'
        exacts [rfl, this, this.symm, rfl]
    rw [(Γ.isThick_arc a i).injOn_box hp hq (by rw [← h', h])]

/-- **A sheet away from the holes** is in the box of the coupon, on the viewer's side above the
strips. -/
theorem exists_sheet_eq_coupon (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) :
    ∃ p ∈ box, Γ.sheet c b z = Γ.coupon c p ∧ ((z : ℂ).im ≠ 0 → p.2.2 * (z : ℂ).im < 0) := by
  refine ⟨_, pushBox_narrowed_mem (Γ.size_pos c) b ⟨z.2, h⟩, Γ.sheet_of_forall_le c b h,
    fun hz => ?_⟩
  obtain ⟨a, ha, e⟩ := exists_im_narrowed h
  have := mul_im_localPush_pos (Γ.size c) (v := (narrowed (Γ.size c) z,
    sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8))) (e ▸ mul_ne_zero ha.ne' hz)
  rw [e, mul_assoc] at this
  rw [pushBox_apply]
  simp only [couponBox]
  linarith [pos_of_mul_pos_right this ha.le]

/-- **A sheet next to a hole** is in the box of the arc, on the viewer's side above the strips. -/
theorem exists_sheet_eq_arc (c : Fin Γ.coupons) (b : Bool) {j : Fin (Γ.size c)}
    {z : couponPage (Γ.size c)} (h : ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    ∃ p ∈ box, Γ.sheet c b z = Γ.arc (Γ.sideArc c b j) b p ∧
      ((z : ℂ).im ≠ 0 → p.2.2 * (z : ℂ).im < 0) := by
  have hp := tubeBox_mem_halfBox b (z.2.2.2 j) h
  obtain ⟨t, ht, e, -⟩ := Γ.exists_half_eq (Γ.sideArc c b j) b hp
  refine ⟨(_, t, _), ⟨hp.1.1, ht, hp.1.2.2⟩, (Γ.sheet_of_le c b h).trans e, fun hz => ?_⟩
  have := mul_im_squared_pos (o := z - (j : ℕ)) (by simpa using hz)
  simp only [tubeBox]
  simp only [sub_im, natCast_im, sub_zero] at this
  linarith

/-- **The viewer's half of a sheet is above the strips**, the other half below them. -/
theorem sheet_mem_side {c : Fin Γ.coupons} (b : Bool) {z : couponPage (Γ.size c)} {up : Bool}
    (hz : cond up ((z : ℂ).im < 0) (0 < (z : ℂ).im)) : Γ.sheet c b z ∈ Γ.side up := by
  have hz₀ : (z : ℂ).im ≠ 0 := by cases up; exacts [ne_of_gt hz, ne_of_lt hz]
  have sign : ∀ {y : ℝ}, y * (z : ℂ).im < 0 → cond up (0 < y) (y < 0) := fun {y} hy => by
    cases up
    exacts [(neg_iff_pos_of_mul_neg hy).2 hz, (pos_iff_neg_of_mul_neg hy).2 hz]
  by_cases h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖
  · obtain ⟨p, hp, e, h⟩ := Γ.exists_sheet_eq_coupon c b h
    exact ⟨p, hp, sign (h hz₀), .inl ⟨c, e.symm⟩⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨p, hp, e, h⟩ := Γ.exists_sheet_eq_arc c b hj.le
    exact ⟨p, hp, sign (h hz₀), .inr ⟨_, b, e.symm⟩⟩

/-- **The side from the bottom to the left end** of the slit is above the strips. -/
theorem cellFace_mem_side_true {x : Γ.Cell} {q : stdSimplex ℝ (Fin 3)}
    (h : (ring x.2.2.2 q).1 = 1) : Γ.cellFace x q ∈ Γ.side true := by
  obtain ⟨c, b, j, m⟩ := x
  have hs : ring m q = ring 2 (edgeCurve 0 1 (unitInterval.symm (ring m q).2)) := by
    rw [ring_leg, unitInterval.symm_symm]
    exact Prod.ext h rfl
  refine Γ.sheet_mem_side b (up := true) ?_
  rw [stdFace_eq_stdFace_iff.2 hs]
  exact im_stdFace_leg (Γ.size_pos c) j _

/-- **The side from the right end of the slit to the top** is below the strips. -/
theorem cellFace_mem_side_false {x : Γ.Cell} {q : stdSimplex ℝ (Fin 3)}
    (h : (ring x.2.2.2 q).1 = -1) : Γ.cellFace x q ∈ Γ.side false := by
  obtain ⟨c, b, j, m⟩ := x
  have hs : ring m q = ring 1 (edgeCurve 1 2 (ring m q).2) := by
    rw [ring_top]
    exact Prod.ext h rfl
  refine Γ.sheet_mem_side b (up := false) ?_
  rw [stdFace_eq_stdFace_iff.2 hs]
  exact im_stdFace_top (Γ.size_pos c) j _

/-- The graph without one coupon has its points above the strips there, and those below. -/
theorem IsErasable.side_erase_subset {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
    (h : Γ.IsErasable D e) (up : Bool) : h.erase.side up ⊆ Γ.side up := by
  rintro x ⟨p, hp, hz, ⟨c, rfl⟩ | ⟨b, i, rfl⟩⟩
  · exact ⟨p, hp, hz, .inl ⟨Γ.keep D c, rfl⟩⟩
  change h.restArc b i p ∈ _
  by_cases hb : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
  · rw [h.restArc_of_mem hb.1 hb.2]
    rcases h.exists_spliced_eq hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e, -⟩
    · exact ⟨(p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, hz, .inr ⟨_, _, e.symm⟩⟩
    · exact ⟨_, Γ.portPlace_mem_box (Γ.first D) (p := (p.1, t, p.2.2)) ⟨hp.1, ht, hp.2.2⟩, hz,
        .inl ⟨_, e.symm⟩⟩
    · exact ⟨(p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, hz, .inr ⟨_, _, e.symm⟩⟩
  · exact ⟨p, hp, hz, .inr ⟨_, _, (congrFun (if_neg hb) p).symm⟩⟩

end CutGraph

end FurtherTheorems.GraphHQFT

end
