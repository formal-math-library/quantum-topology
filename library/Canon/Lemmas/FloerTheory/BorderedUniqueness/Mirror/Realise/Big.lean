/-
The big square of each corner of a code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Gluing
import Mathlib.Topology.Algebra.Order.Field

/-!
# Big squares

The four small squares of a corner form the square `[0, 2]²`, with the crossing at `0` and the
middle of the face at `2 + 2i`.  The glued space is the union of these squares, glued along the
axes, and along the other sides by the two permutations, each on one half.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.bigPt`: the point with a coordinate in a big square.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.bigPt_congr`: what the gluing respects is a function of
  the point.
* `FloerTheory.BorderedUniqueness.Realise.isQuotientMap_bigPt`: the space is a quotient of the big
  squares.
-/

noncomputable section

open Set Complex Equiv Topology

namespace FloerTheory.BorderedUniqueness.Realise

variable {m : ℕ} {ν σ : Perm (Fin m × ZMod 4)}

/-- A real number moved into `[-1/2, 1/2]`. -/
def clamp (x : ℝ) : ℝ :=
  max (-(1 / 2)) (min (1 / 2) x)

theorem clamp_mem (x : ℝ) : |clamp x| ≤ 1 / 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (h : |x| ≤ 1 / 2) : clamp x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clamp, min_eq_right h2, max_eq_right h1]

theorem clamp_half : clamp (1 / 2) = 1 / 2 :=
  clamp_eq (by norm_num)

/-- The nearest point of the square. -/
def project (w : ℂ) : square :=
  ⟨clamp w.re + clamp w.im * I, by simp [square]; exact ⟨by simpa using clamp_mem w.re,
    by simpa using clamp_mem w.im⟩⟩

theorem continuous_project : Continuous project := by
  refine Continuous.subtype_mk ?_ _
  unfold clamp
  fun_prop

theorem project_coe (w : square) : project w = w := by
  refine Subtype.ext (Complex.ext ?_ ?_)
  · simpa [project] using clamp_eq w.2.1
  · simpa [project] using clamp_eq w.2.2

/-- The point of a small square nearest to a coordinate. -/
def subPt (ν σ : Perm (Fin m × ZMod 4)) (x : Sub m) (w : ℂ) : (squares ν σ).Space :=
  (squares ν σ).pt ⟨x, project w⟩

theorem continuous_subPt (x : Sub m) : Continuous (subPt ν σ x) :=
  (squares ν σ).continuous_pt.comp (continuous_sigmaMk.comp continuous_project)

theorem subPt_coe (x : Sub m) (w : square) : subPt ν σ x w = (squares ν σ).pt ⟨x, w⟩ := by
  rw [subPt, project_coe]

/-- Neighbouring small squares of one big square meet along a seam. -/
theorem subPt_seam (d : Fin m × ZMod 4) (k : ZMod 4) (y : ℝ) :
    subPt ν σ (d, k) (1 / 2 + y * I) = subPt ν σ (d, k + 1) (y + 1 / 2 * I) := by
  set t : Icc (0 : ℝ) 1 := ⟨clamp y + 1 / 2, by
    obtain ⟨h1, h2⟩ := abs_le.1 (clamp_mem y)
    constructor <;> linarith⟩
  have h := (squares ν σ).pt_side_pair ((d, k), 1) t
  rw [pair_one] at h
  have e1 : (⟨(d, k), project (1 / 2 + y * I)⟩ : (squares ν σ).Point) =
      (squares ν σ).side ((d, k), 1) t := (squares ν σ).point_ext rfl (by
    refine Complex.ext ?_ ?_ <;>
      simp [project, SquareGluing.side, sidePoint, turn_one, t] <;> simpa using clamp_half)
  have e2 : (⟨(d, k + 1), project (y + 1 / 2 * I)⟩ : (squares ν σ).Point) =
      (squares ν σ).side ((d, k + 1), 2) (SquareGluing.flipTime t) :=
    (squares ν σ).point_ext rfl (by
      refine Complex.ext ?_ ?_ <;>
        simp [project, SquareGluing.side, SquareGluing.flipTime, sidePoint, turn_two, t] <;>
        first | exact clamp_half | simpa using clamp_half | ring)
  rw [subPt, subPt, e1, e2]
  exact h.symm

/-- The coordinate in a small square of a coordinate in the big one. -/
def toLocal (k : ZMod 4) (z : ℂ) : ℂ :=
  (z - (1 + I)) / turn k + (1 + I) / 2

/-- The coordinate in the big square of a coordinate in a small one. -/
def toBig (k : ZMod 4) (w : ℂ) : ℂ :=
  1 + I + turn k * (w - (1 + I) / 2)

theorem toLocal_toBig (k : ZMod 4) (w : ℂ) : toLocal k (toBig k w) = w := by
  rw [toLocal, toBig, add_sub_cancel_left, mul_div_cancel_left₀ _ (turn_ne_zero k),
    sub_add_cancel]

theorem toBig_toLocal (k : ZMod 4) (z : ℂ) : toBig k (toLocal k z) = z := by
  rw [toLocal, toBig, add_sub_cancel_right, mul_div_cancel₀ _ (turn_ne_zero k), add_sub_cancel]

/-- The part of the big square at a vertex. -/
def quarter (k : ZMod 4) : Set ℂ :=
  {z | toLocal k z ∈ square}

/-- The point with a coordinate in the big square of a corner. -/
def bigPt (ν σ : Perm (Fin m × ZMod 4)) (d : Fin m × ZMod 4) (z : ℂ) : (squares ν σ).Space :=
  if z.re ≤ 1 then
    if z.im ≤ 1 then subPt ν σ (d, 0) (toLocal 0 z) else subPt ν σ (d, 3) (toLocal 3 z)
  else if z.im ≤ 1 then subPt ν σ (d, 1) (toLocal 1 z) else subPt ν σ (d, 2) (toLocal 2 z)

theorem seam_zero_one (d : Fin m × ZMod 4) {z : ℂ} (h : z.re = 1) :
    subPt ν σ (d, 0) (toLocal 0 z) = subPt ν σ (d, 1) (toLocal 1 z) := by
  have := subPt_seam (ν := ν) (σ := σ) d 0 (z.im - 1 / 2)
  rw [zero_add] at this
  convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
    simp [toLocal, turn_zero, turn_one, div_I, h] <;> ring

theorem seam_one_two (d : Fin m × ZMod 4) {z : ℂ} (h : z.im = 1) :
    subPt ν σ (d, 1) (toLocal 1 z) = subPt ν σ (d, 2) (toLocal 2 z) := by
  have := subPt_seam (ν := ν) (σ := σ) d 1 (3 / 2 - z.re)
  rw [show (1 : ZMod 4) + 1 = 2 from rfl] at this
  convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
    simp [toLocal, turn_one, turn_two, div_I, div_neg, h] <;> ring

theorem seam_two_three (d : Fin m × ZMod 4) {z : ℂ} (h : z.re = 1) :
    subPt ν σ (d, 2) (toLocal 2 z) = subPt ν σ (d, 3) (toLocal 3 z) := by
  have := subPt_seam (ν := ν) (σ := σ) d 2 (3 / 2 - z.im)
  rw [show (2 : ZMod 4) + 1 = 3 from rfl] at this
  convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
    simp [toLocal, turn_two, turn_three, div_I, div_neg, h] <;> ring

theorem seam_three_zero (d : Fin m × ZMod 4) {z : ℂ} (h : z.im = 1) :
    subPt ν σ (d, 3) (toLocal 3 z) = subPt ν σ (d, 0) (toLocal 0 z) := by
  have := subPt_seam (ν := ν) (σ := σ) d 3 (z.re - 1 / 2)
  rw [show (3 : ZMod 4) + 1 = 0 from rfl] at this
  convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
    simp [toLocal, turn_zero, turn_three, div_I, div_neg, h] <;> ring

theorem continuous_bigPt (d : Fin m × ZMod 4) : Continuous (bigPt ν σ d) := by
  have hl : ∀ k, Continuous fun z => subPt ν σ (d, k) (toLocal k z) := fun k =>
    (continuous_subPt _).comp (by unfold toLocal; fun_prop)
  refine continuous_if_le continuous_re continuous_const
    (continuous_if_le continuous_im continuous_const (hl 0).continuousOn (hl 3).continuousOn
      fun z hz => (seam_three_zero d hz).symm).continuousOn
    (continuous_if_le continuous_im continuous_const (hl 1).continuousOn (hl 2).continuousOn
      fun z hz => seam_one_two d hz).continuousOn fun z hz => ?_
  by_cases h : z.im ≤ 1
  · rw [if_pos h, if_pos h, seam_zero_one d hz]
  · rw [if_neg h, if_neg h, seam_two_three d hz]

theorem mem_quarter {z : ℂ} {k : ZMod 4} : z ∈ quarter k ↔
    (if k = 0 ∨ k = 3 then z.re ∈ Icc (0 : ℝ) 1 else z.re ∈ Icc (1 : ℝ) 2) ∧
      (if k = 0 ∨ k = 1 then z.im ∈ Icc (0 : ℝ) 1 else z.im ∈ Icc (1 : ℝ) 2) := by
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    simp +decide [quarter, square, toLocal, turn_zero, turn_one, turn_two, turn_three, div_I,
      div_neg, abs_le] <;>
    constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [h.1.1, h.1.2, h.2.1, h.2.2]

/-- In each quarter the point is the point of its small square. -/
theorem bigPt_eq_subPt (d : Fin m × ZMod 4) {k : ZMod 4} {z : ℂ} (hz : z ∈ quarter k) :
    bigPt ν σ d z = subPt ν σ (d, k) (toLocal k z) := by
  rw [mem_quarter] at hz
  obtain ⟨h1, h2⟩ := hz
  unfold bigPt
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;> simp +decide at h1 h2
  · rw [if_pos h1.2, if_pos h2.2]
  · rcases h1.1.eq_or_lt with e | e
    · rw [if_pos e.symm.le, if_pos h2.2, seam_zero_one d e.symm]
    · rw [if_neg e.not_ge, if_pos h2.2]
  · rcases h1.1.eq_or_lt with e | e <;> rcases h2.1.eq_or_lt with e' | e'
    · rw [if_pos e.symm.le, if_pos e'.symm.le, seam_zero_one d e.symm, seam_one_two d e'.symm]
    · rw [if_pos e.symm.le, if_neg e'.not_ge, seam_two_three d e.symm]
    · rw [if_neg e.not_ge, if_pos e'.symm.le, seam_one_two d e'.symm]
    · rw [if_neg e.not_ge, if_neg e'.not_ge]
  · rcases h2.1.eq_or_lt with e | e
    · rw [if_pos h1.2, if_pos e.symm.le, seam_three_zero d e.symm]
    · rw [if_pos h1.2, if_neg e.not_ge]

/-- A point of a small square has its coordinate in the big one. -/
theorem bigPt_toBig (d : Fin m × ZMod 4) (k : ZMod 4) {w : ℂ} (hw : w ∈ square) :
    bigPt ν σ d (toBig k w) = (squares ν σ).pt ⟨(d, k), ⟨w, hw⟩⟩ := by
  rw [bigPt_eq_subPt d (k := k) (show toLocal k (toBig k w) ∈ square by rwa [toLocal_toBig]),
    toLocal_toBig]
  exact subPt_coe _ ⟨w, hw⟩

/-- The big square. -/
def bigSquare : Set ℂ :=
  {z | z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 2}

theorem exists_quarter {z : ℂ} (hz : z ∈ bigSquare) : ∃ k, z ∈ quarter k := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rcases le_total z.re 1 with a | a <;> rcases le_total z.im 1 with b | b
  · exact ⟨0, mem_quarter.2 (by simp +decide [h1, h3, a, b])⟩
  · exact ⟨3, mem_quarter.2 (by simp +decide [h1, h4, a, b])⟩
  · exact ⟨1, mem_quarter.2 (by simp +decide [h2, h3, a, b])⟩
  · exact ⟨2, mem_quarter.2 (by simp +decide [h2, h4, a, b])⟩

theorem toBig_mem {k : ZMod 4} {w : ℂ} (hw : w ∈ square) : toBig k w ∈ bigSquare := by
  have h : toBig k w ∈ quarter k := by
    show toLocal k (toBig k w) ∈ square
    rwa [toLocal_toBig]
  rw [mem_quarter] at h
  obtain ⟨h1, h2⟩ := h
  split_ifs at h1 h2 <;>
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- Every point has a coordinate. -/
theorem exists_bigPt (x : (squares ν σ).Space) : ∃ d, ∃ z ∈ bigSquare, bigPt ν σ d z = x := by
  obtain ⟨⟨⟨d, k⟩, w⟩, rfl⟩ := (squares ν σ).surjective_pt x
  exact ⟨d, _, toBig_mem w.2, bigPt_toBig d k w.2⟩

/-- **What respects the gluing of the big squares is a function of the point.** -/
theorem bigPt_congr {α : Sort*} (f : Fin m × ZMod 4 → ℂ → α)
    (haxis : ∀ d, ∀ v ∈ Icc (0 : ℝ) 2, f d (v * I) = f (d.1, d.2 + 1) v)
    (hnear : ∀ d, ∀ v ∈ Icc (0 : ℝ) 1, f d (2 + v * I) = f (ν d) (v + 2 * I))
    (hfar : ∀ d, ∀ v ∈ Icc (1 : ℝ) 2, f d (2 + v * I) = f (σ d) (v + 2 * I))
    {d e : Fin m × ZMod 4} {z w : ℂ} (hz : z ∈ bigSquare) (hw : w ∈ bigSquare)
    (h : bigPt ν σ d z = bigPt ν σ e w) : f d z = f e w := by
  set S := squares ν σ
  set F : S.Point → α := fun p => f p.1.1 (toBig p.1.2 p.2.1) with hF
  have h0 : ∀ (x : Sub m) (t : Icc (0 : ℝ) 1),
      F (S.side (sideMap ν σ x, 3) (SquareGluing.flipTime t)) = F (S.side (x, 0) t) := by
    rintro ⟨⟨p, j⟩, k⟩ t
    obtain ⟨t0, t1⟩ := t.2
    simp only [F, SquareGluing.side, SquareGluing.flipTime]
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl
    · have := haxis (p, j - 1) t ⟨t0, by linarith⟩
      simp only [sub_add_cancel] at this
      rw [sideMap_zero]
      convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
        simp [toBig, sidePoint, turn_zero, turn_three] <;> ring
    · have := hnear (p, j) t t.2
      rw [sideMap_one]
      convert this.symm using 2 <;> refine Complex.ext ?_ ?_ <;>
        simp [toBig, sidePoint, turn_zero, turn_one, turn_three] <;> ring
    · have := hfar (σ.symm (p, j)) (2 - t) ⟨by linarith, by linarith⟩
      rw [Equiv.apply_symm_apply] at this
      rw [sideMap_two]
      convert this using 2 <;> first | rfl | refine Complex.ext ?_ ?_ <;>
        simp [toBig, sidePoint, turn_zero, turn_two, turn_three] <;> ring
    · have := haxis (p, j) (2 - t) ⟨by linarith, by linarith⟩
      rw [sideMap_three]
      convert this.symm using 2 <;> refine Complex.ext ?_ ?_ <;>
        simp [toBig, sidePoint, turn_zero, turn_one, turn_three] <;> ring
  have h1 : ∀ (d : Fin m × ZMod 4) (k : ZMod 4) (t : Icc (0 : ℝ) 1),
      F (S.side ((d, k + 1), 2) (SquareGluing.flipTime t)) = F (S.side ((d, k), 1) t) := by
    intro d k t
    simp only [F, SquareGluing.side, SquareGluing.flipTime]
    congr 1
    rw [toBig, toBig, sidePoint, sidePoint, turn_add, turn_one, turn_two]
    push_cast
    linear_combination (turn k / 2) * I_sq
  have hpair : ∀ s (t : Icc (0 : ℝ) 1),
      F (S.side (S.pair s) (SquareGluing.flipTime t)) = F (S.side s t) := by
    rintro ⟨x, i⟩ t
    rcases zmod_four_cases i with rfl | rfl | rfl | rfl
    · rw [pair_zero]; exact h0 x t
    · obtain ⟨d, k⟩ := x
      rw [pair_one]; exact h1 d k t
    · obtain ⟨d, k⟩ := x
      rw [pair_two]
      have := h1 d (k - 1) (SquareGluing.flipTime t)
      rw [sub_add_cancel, SquareGluing.flipTime_flipTime] at this
      exact this.symm
    · rw [pair_three]
      have := h0 ((sideMap ν σ).symm x) (SquareGluing.flipTime t)
      rw [Equiv.apply_symm_apply, SquareGluing.flipTime_flipTime] at this
      exact this.symm
  have hrot : ∀ c c', S.rot.SameCycle c c' → F (S.vert c) = F (S.vert c') := by
    have hstep : ∀ c, F (S.vert (S.rot c)) = F (S.vert c) := fun c => by
      have := hpair (c.1, c.2 - 1) ⟨1, right_mem_Icc.2 zero_le_one⟩
      rw [show SquareGluing.flipTime ⟨1, right_mem_Icc.2 zero_le_one⟩ =
        (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) from Subtype.ext (sub_self _)] at this
      refine this.trans (congrArg F (S.point_ext rfl ?_))
      show sidePoint (c.2 - 1) 1 = vertex c.2
      rw [sidePoint_one, sub_add_cancel]
    intro c c' hc
    obtain ⟨i, rfl⟩ := hc.exists_nat_pow_eq
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, hstep]
      exact ih (Perm.sameCycle_pow_right.2 (.refl _ _))
  have hcongr : ∀ p p', S.pt p = S.pt p' → F p = F p' := fun p p' hp => by
    rcases S.pt_eq_pt.1 hp with rfl | ⟨s, t, -, rfl, rfl⟩ | ⟨c, c', hc, rfl, rfl⟩
    · rfl
    · exact (hpair s t).symm
    · exact hrot c c' hc
  obtain ⟨k, hk⟩ := exists_quarter hz
  obtain ⟨l, hl⟩ := exists_quarter hw
  rw [← toBig_toLocal k z, ← toBig_toLocal l w, bigPt_toBig d k hk, bigPt_toBig e l hl] at h
  have := hcongr _ _ h
  simpa only [F, toBig_toLocal] using this

/-- The axes of consecutive corners at one crossing are glued. -/
theorem bigPt_axis (d : Fin m × ZMod 4) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 2) :
    bigPt ν σ d (v * I) = bigPt ν σ (d.1, d.2 + 1) v := by
  rcases le_total v 1 with h | h
  · rw [show (v * I : ℂ) = toBig 0 (sidePoint 3 (1 - v)) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero, turn_three] <;> ring,
      show (v : ℂ) = toBig 0 (sidePoint 0 v) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero] <;> ring,
      bigPt_toBig _ 0 (sidePoint_mem 3 (by constructor <;> linarith [hv.1])),
      bigPt_toBig _ 0 (sidePoint_mem 0 ⟨hv.1, h⟩)]
    have e := (squares ν σ).pt_side_pair ((((d.1, d.2 + 1) : Fin m × ZMod 4), 0), 0) ⟨v, hv.1, h⟩
    rw [pair_zero, sideMap_zero, add_sub_cancel_right] at e
    exact e
  · rw [show (v * I : ℂ) = toBig 3 (sidePoint 0 (2 - v)) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero, turn_three] <;> ring,
      show (v : ℂ) = toBig 1 (sidePoint 3 (v - 1)) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_one, turn_three] <;> ring,
      bigPt_toBig _ 3 (sidePoint_mem 0 (by constructor <;> linarith [hv.2])),
      bigPt_toBig _ 1 (sidePoint_mem 3 (by constructor <;> linarith [hv.2]))]
    have e := (squares ν σ).pt_side_pair ((d, 3), 0) ⟨2 - v, by linarith [hv.2], by linarith⟩
    rw [pair_zero, sideMap_three] at e
    refine Eq.trans (Eq.symm (e.trans rfl)) (congrArg (squares ν σ).pt
      ((squares ν σ).point_ext rfl ?_))
    show sidePoint 3 (1 - (2 - v)) = sidePoint 3 (v - 1)
    congr 1
    ring

/-- The half of the side next to the arc is glued by the first permutation. -/
theorem bigPt_near (d : Fin m × ZMod 4) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    bigPt ν σ d (2 + v * I) = bigPt ν σ (ν d) (v + 2 * I) := by
  rw [show (2 + v * I : ℂ) = toBig 1 (sidePoint 0 v) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero, turn_one] <;> ring,
    show (v + 2 * I : ℂ) = toBig 3 (sidePoint 3 (1 - v)) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_three] <;> ring,
    bigPt_toBig _ 1 (sidePoint_mem 0 hv),
    bigPt_toBig _ 3 (sidePoint_mem 3 (by constructor <;> linarith [hv.1, hv.2]))]
  have e := (squares ν σ).pt_side_pair ((d, 1), 0) ⟨v, hv⟩
  rw [pair_zero, sideMap_one] at e
  exact e.symm

/-- The half of the side next to the middle of the face is glued by the second permutation. -/
theorem bigPt_far (d : Fin m × ZMod 4) {v : ℝ} (hv : v ∈ Icc (1 : ℝ) 2) :
    bigPt ν σ d (2 + v * I) = bigPt ν σ (σ d) (v + 2 * I) := by
  rw [show (2 + v * I : ℂ) = toBig 2 (sidePoint 3 (v - 1)) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_two, turn_three] <;> ring,
    show (v + 2 * I : ℂ) = toBig 2 (sidePoint 0 (2 - v)) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero, turn_two] <;> ring,
    bigPt_toBig _ 2 (sidePoint_mem 3 (by constructor <;> linarith [hv.1, hv.2])),
    bigPt_toBig _ 2 (sidePoint_mem 0 (by constructor <;> linarith [hv.1, hv.2]))]
  have e := (squares ν σ).pt_side_pair ((σ d, 2), 0) ⟨2 - v, by linarith [hv.2], by linarith [hv.1]⟩
  rw [pair_zero, sideMap_two, Equiv.symm_apply_apply] at e
  refine Eq.trans ?_ e
  refine congrArg (squares ν σ).pt ((squares ν σ).point_ext rfl ?_)
  show sidePoint 3 (v - 1) = sidePoint 3 (1 - (2 - v))
  congr 1
  ring

theorem isCompact_bigSquare : IsCompact bigSquare := by
  have h : bigSquare = Icc (0 : ℝ) 2 ×ℂ Icc (0 : ℝ) 2 := by
    ext z
    simp [bigSquare, mem_reProdIm]
  exact h ▸ isCompact_Icc.reProdIm isCompact_Icc

/-- **The space is a quotient of the big squares.** -/
theorem isQuotientMap_bigPt :
    IsQuotientMap fun x : (Σ _ : Fin m × ZMod 4, bigSquare) => bigPt ν σ x.1 x.2.1 := by
  have : CompactSpace bigSquare := isCompact_iff_compactSpace.1 isCompact_bigSquare
  have hc : Continuous fun x : (Σ _ : Fin m × ZMod 4, bigSquare) => bigPt ν σ x.1 x.2.1 :=
    continuous_sigma fun d => (continuous_bigPt d).comp continuous_subtype_val
  refine hc.isClosedMap.isQuotientMap hc fun x => ?_
  obtain ⟨d, z, hz, rfl⟩ := exists_bigPt x
  exact ⟨⟨d, z, hz⟩, rfl⟩

end FloerTheory.BorderedUniqueness.Realise

end
