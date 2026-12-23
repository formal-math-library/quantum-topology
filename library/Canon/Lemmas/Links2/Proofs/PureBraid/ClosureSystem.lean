/-
The loops through a pure braid as a strand system.
-/
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.ClaspLinking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The loops through a pure braid as a strand system

The loops that close a pure braid by return paths (`Canon.BraidWord.PureLoop.loop`) are read as
points that turn about an axis, and compared with the strands of the closed-up word.

## Main definitions

* `Published2.Links.PureBraidClosure.loopSystem`: the loops as points turning about the axis.

## Main results

* `Published2.Links.PureBraidClosure.isIsotopicMatching_closedLink`: their link is isotopic to the
  link of the closed-up word.
-/

noncomputable section

open Set Function
open scoped Real ContDiff
open Real (smoothTransition)

namespace Published2.Links.PureBraidClosure

open Canon Canon.BraidWord Canon.BraidWord.PureLoop Canon.StrandSystem
open Canon.BraidWord.StrandLoop (step)
open Canon.BraidGroup (toPerm ofWord)

variable {n : ℕ} (w : BraidWord n)

/-- The time in the word at which the loops are at the angle `t`. -/
def wordTime (t : ℝ) : ℝ := w.length * (1 / 2 - 2 * Real.sin (2 * π * t))

/-- The position of a loop along the axis, at the angle `t`. -/
def slotPos (p : Fin n) (t : ℝ) : ℝ := loop w p (1 / 2 - t) 0

/-- The depth of a loop against the return path, at the angle `t`. -/
def depth (p : Fin n) (t : ℝ) : ℝ := front (1 / 2 - t) * strandY w p (wordTime w t)

/-- The height of a loop at the angle `t`. -/
theorem height_half_sub (t : ℝ) : height (1 / 2 - t) = 1 / 2 + 2 * Real.sin (2 * π * t) := by
  rw [height, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.sin_pi_sub]

/-- The position along the axis in terms of the strand of the word. -/
theorem slotPos_eq (p : Fin n) (t : ℝ) : slotPos w p t =
    (p : ℝ) + 1 + front (1 / 2 - t) * (strandX w p (wordTime w t) - ((p : ℝ) + 1)) := by
  have h : (w.length : ℝ) * (1 - height (1 / 2 - t)) = wordTime w t := by
    rw [height_half_sub, wordTime]; ring
  rw [← h]
  rfl

/-- The depth is the second coordinate of the loop without the detour to the return path. -/
theorem depth_eq (p : Fin n) (t : ℝ) :
    depth w p t = loop w p (1 / 2 - t) 1 - 10 * (1 - front (1 / 2 - t)) := by
  have h : (w.length : ℝ) * (1 - height (1 / 2 - t)) = wordTime w t := by
    rw [height_half_sub, wordTime]; ring
  rw [depth, ← h]
  exact (add_sub_cancel_right _ _).symm

/-- The weight of the strands in a loop at the angle `t`. -/
theorem front_half_sub (t : ℝ) : front (1 / 2 - t) = (1 - step (Real.cos (2 * π * t))) / 2 := by
  rw [front, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.cos_pi_sub, StrandLoop.step_neg]
  ring

/-- The point of a loop at the angle `t`. -/
theorem loop_half_sub (p : Fin n) (t : ℝ) : loop w p (1 / 2 - t) =
    !₂[slotPos w p t, depth w p t + 5 * (1 + step (Real.cos (2 * π * t))),
      1 / 2 + 2 * Real.sin (2 * π * t)] := by
  ext j
  fin_cases j
  · rfl
  · show loop w p (1 / 2 - t) 1 = depth w p t + 5 * (1 + step (Real.cos (2 * π * t)))
    rw [depth_eq, front_half_sub]
    ring
  · exact height_half_sub t

/-- The position along the axis is smooth. -/
theorem contDiff_slotPos (p : Fin n) : ContDiff ℝ ∞ (slotPos w p) :=
  (contDiff_euclidean.1 (contDiff_loop w p) 0).comp
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 - t)

/-- The depth is smooth. -/
theorem contDiff_depth (p : Fin n) : ContDiff ℝ ∞ (depth w p) := by
  rw [funext (depth_eq w p)]
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 - t := by fun_prop
  exact ((contDiff_euclidean.1 (contDiff_loop w p) 1).comp h).sub
    (contDiff_const.mul (contDiff_const.sub (contDiff_front.comp h)))

/-- The loops close up after a full turn. -/
theorem loop_half_sub_add_one (p : Fin n) (t : ℝ) :
    loop w p (1 / 2 - (t + 1)) = loop w p (1 / 2 - t) := by
  have h := loop_periodic w p (1 / 2 - (t + 1))
  rw [← h]
  congr 1
  ring

/-- The position along the axis has period one. -/
theorem slotPos_add_one (p : Fin n) (t : ℝ) : slotPos w p (t + 1) = slotPos w p t :=
  congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (loop_half_sub_add_one w p t)

/-- The depth has period one. -/
theorem depth_add_one (p : Fin n) (t : ℝ) : depth w p (t + 1) = depth w p t := by
  have h : front (1 / 2 - (t + 1)) = front (1 / 2 - t) := by
    rw [front_half_sub, front_half_sub, mul_add, mul_one, Real.cos_add_two_pi]
  rw [depth_eq, depth_eq, loop_half_sub_add_one, h]

/-- The depth is at most one half. -/
theorem abs_depth_le (p : Fin n) (t : ℝ) : |depth w p t| ≤ 1 / 2 := by
  rw [depth, abs_mul, abs_of_nonneg (front_bounds _).2]
  exact (mul_le_of_le_one_left (abs_nonneg _) (front_bounds _).1).trans (strand_mem_box w p _).2

/-- The loops in front move as the strands of the word. -/
theorem eq_strand_of_moving (p : Fin n) {t : ℝ} (hs : |Real.sin (2 * π * t)| < 1 / 4)
    (hc : Real.cos (2 * π * t) < 0) :
    slotPos w p t = strandX w p (wordTime w t) ∧ depth w p t = strandY w p (wordTime w t) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  have hf := front_of_pos (t := 1 / 2 - t)
    (by rw [height_half_sub]; exact ⟨by linarith, by linarith⟩) (by
      rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.cos_pi_sub]
      exact (neg_pos.2 hc).le)
  exact ⟨by rw [slotPos_eq, hf]; ring, by rw [depth, hf, one_mul]⟩

variable {w} in
/-- A loop only moves against the return path near the angle one half. -/
theorem eq_base_of_rest (hw : toPerm (ofWord w) = 1) (p : Fin n) {t : ℝ}
    (h : 1 / 4 ≤ |Real.sin (2 * π * t)| ∨ 0 ≤ Real.cos (2 * π * t)) :
    slotPos w p t = (p : ℝ) + 1 ∧ depth w p t = 0 := by
  have hv : (w.length : ℝ) * (1 - height (1 / 2 - t)) = wordTime w t := by
    rw [height_half_sub, wordTime]; ring
  by_cases hs : 1 / 4 ≤ |Real.sin (2 * π * t)|
  · have hz : height (1 / 2 - t) ∉ Ioo (0 : ℝ) 1 := by
      rw [height_half_sub]
      rintro ⟨h₁, h₂⟩
      exact hs.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨hX, hY⟩ := strand_outside w hw p hz
    rw [hv] at hX hY
    exact ⟨by rw [slotPos_eq, hX]; ring, by rw [depth, hY, mul_zero]⟩
  · have hc := h.resolve_left hs
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hs)
    have hz : height (1 / 2 - t) ∈ Icc (0 : ℝ) 1 := by
      rw [height_half_sub]
      exact ⟨by linarith, by linarith⟩
    have hc' : Real.cos (2 * π * t) ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      rw [h0] at this
      nlinarith
    have hf := front_of_neg hz (by
      rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.cos_pi_sub]
      exact neg_lt_zero.2 (lt_of_le_of_ne hc hc'.symm))
    exact ⟨by rw [slotPos_eq, hf]; ring, by rw [depth, hf, zero_mul]⟩

variable {w} in
/-- At every angle the loops are at different places. -/
theorem injective_slotPos_depth (hw : toPerm (ofWord w) = 1) (t : ℝ) :
    Injective fun p => (slotPos w p t, depth w p t) :=
  fun p q h => by
    simp only [Prod.mk.injEq] at h
    refine (loop_eq_imp w hw (p := p) (q := q) (s := 1 / 2 - t) (t := 1 / 2 - t) ?_).1
    rw [loop_half_sub, loop_half_sub, h.1, h.2]

/-- A smooth cutoff: one between the times `1/5` and `4/5`, zero before `1/10` and after `9/10`. -/
def cutoff (t : ℝ) : ℝ := smoothTransition (10 * t - 1) * smoothTransition (9 - 10 * t)

/-- The cutoff vanishes at the start of the unit of time. -/
theorem cutoff_of_le {t : ℝ} (h : t ≤ 1 / 10) : cutoff t = 0 := by
  rw [cutoff, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The cutoff vanishes at the end of the unit of time. -/
theorem cutoff_of_ge {t : ℝ} (h : 9 / 10 ≤ t) : cutoff t = 0 := by
  rw [cutoff, smoothTransition.zero_of_nonpos (x := 9 - 10 * t) (by linarith), mul_zero]

/-- The cutoff is one in the middle of the unit of time. -/
theorem cutoff_of_mem {t : ℝ} (h : t ∈ Icc (1 / 5 : ℝ) (4 / 5)) : cutoff t = 1 := by
  rw [cutoff, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), mul_one]

/-- At a time between `1/10` and `1/4` the height is above the box. -/
theorem le_sin_of_mem {t : ℝ} (h₁ : 1 / 10 ≤ t) (h₂ : t ≤ 1 / 4) :
    1 / 4 ≤ Real.sin (2 * π * t) := by
  have hπ := Real.pi_pos
  have h := Real.mul_le_sin (x := 2 * π * t) (by positivity) (by nlinarith)
  have e : 2 / π * (2 * π * t) = 4 * t := by field_simp; ring
  linarith

/-- At a time between `3/4` and `9/10` the height is below the box. -/
theorem sin_le_of_mem {t : ℝ} (h₁ : 3 / 4 ≤ t) (h₂ : t ≤ 9 / 10) :
    Real.sin (2 * π * t) ≤ -(1 / 4) := by
  have h := le_sin_of_mem (t := 1 - t) (by linarith) (by linarith)
  rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.sin_two_pi_sub] at h
  linarith

/-- In the first quarter of a turn the loops are on the side of the return path. -/
theorem cos_nonneg_of_le {t : ℝ} (h₀ : 0 ≤ t) (h : t ≤ 1 / 4) : 0 ≤ Real.cos (2 * π * t) := by
  have hπ := Real.pi_pos
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

/-- In the last quarter of a turn the loops are on the side of the return path. -/
theorem cos_nonneg_of_ge {t : ℝ} (h₀ : t ≤ 1) (h : 3 / 4 ≤ t) : 0 ≤ Real.cos (2 * π * t) := by
  have h := cos_nonneg_of_le (t := 1 - t) (by linarith) (by linarith)
  rwa [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.cos_two_pi_sub] at h

/-- The time in the word on the way from a run through the middle third of the unit of time, in the
weight `1 - u`, to the run of the loops, in the weight `u`. -/
def blendTime (u t : ℝ) : ℝ :=
  (1 - u) * ((t - 1 / 3) * (3 * (w.length + 1))) + u * wordTime w t

/-- The strands of the word run in the time `blendTime`, at rest near the ends of the unit of
time. -/
def blend (u : ℝ) (p : Fin n) (t : ℝ) : ℝ × ℝ :=
  base p + cutoff t • ((track w).point p (blendTime w u t) - base p)

/-- The strands in the blended time are smooth in the weight and the time. -/
theorem contDiff_blend (p : Fin n) : ContDiff ℝ ∞ fun x : ℝ × ℝ => blend w x.1 p x.2 := by
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => cutoff x.2 :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop))
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => blendTime w x.1 x.2 := by
    unfold blendTime wordTime
    fun_prop
  exact contDiff_const.add (hc.smul ((((track w).contDiff p).comp ht).sub contDiff_const))

/-- Outside the time of the word its strands are at rest. -/
theorem track_point_of_notMem (hw : toPerm (ofWord w) = 1) (p : Fin n) {v : ℝ}
    (h : v ≤ 0 ∨ (w.length : ℝ) ≤ v) : (track w).point p v = base p := by
  rcases h with h | h
  · exact (track w).before p v h
  · refine ((track w).after p v h).trans ?_
    show base ((toPerm (ofWord w))⁻¹ p) = base p
    rw [hw, inv_one, Equiv.Perm.one_apply]

/-- While the cutoff is neither zero nor one the strands are at rest. -/
theorem blendTime_notMem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (h : t ∈ Icc (1 / 10 : ℝ) (1 / 5) ∨ t ∈ Icc (4 / 5 : ℝ) (9 / 10)) :
    blendTime w u t ≤ 0 ∨ (w.length : ℝ) ≤ blendTime w u t := by
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  rcases h with h | h
  · left
    have hs := le_sin_of_mem h.1 (h.2.trans (by norm_num))
    have h₁ : (t - 1 / 3) * (3 * ((w.length : ℝ) + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by linarith)
    have h₂ : wordTime w t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl (by linarith)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) h₁)
      (mul_nonpos_of_nonneg_of_nonpos hu.1 h₂)
  · right
    have hs := sin_le_of_mem (le_trans (by norm_num) h.1) h.2
    have h₁ : (w.length : ℝ) ≤ (t - 1 / 3) * (3 * ((w.length : ℝ) + 1)) := by nlinarith [h.1]
    have h₂ : (w.length : ℝ) ≤ wordTime w t := le_mul_of_one_le_right hl (by linarith)
    unfold blendTime
    nlinarith [hu.1, hu.2]

/-- The strands in the blended time are at different places. -/
theorem injective_blend (hw : toPerm (ofWord w) = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Injective fun p => blend w u p t := by
  have hbase : (∀ p, blend w u p t = base p) → Injective fun p => blend w u p t := fun h p q hpq =>
    base_injective ((h p).symm.trans (hpq.trans (h q)))
  have hrest : (t ∈ Icc (1 / 10 : ℝ) (1 / 5) ∨ t ∈ Icc (4 / 5 : ℝ) (9 / 10)) →
      Injective fun p => blend w u p t := fun h => hbase fun p => by
    rw [blend, track_point_of_notMem w hw p (blendTime_notMem w hu h), sub_self, smul_zero,
      add_zero]
  rcases le_total t (1 / 10) with h₁ | h₁
  · exact hbase fun p => by rw [blend, cutoff_of_le h₁, zero_smul, add_zero]
  rcases le_total t (1 / 5) with h₂ | h₂
  · exact hrest (Or.inl ⟨h₁, h₂⟩)
  rcases le_total t (4 / 5) with h₃ | h₃
  · intro p q hpq
    simp only [blend, cutoff_of_mem ⟨h₂, h₃⟩, one_smul, add_sub_cancel] at hpq
    exact (track w).injective _ hpq
  rcases le_total t (9 / 10) with h₄ | h₄
  · exact hrest (Or.inr ⟨h₃, h₄⟩)
  · exact hbase fun p => by rw [blend, cutoff_of_ge h₄, zero_smul, add_zero]

/-- The strands of the word, run in the time of the loops. -/
def loopTrack (hw : toPerm (ofWord w) = 1) : Track n where
  perm := 1
  len := 1
  point := blend w 1
  len_nonneg := zero_le_one
  contDiff p := (contDiff_blend w p).comp (contDiff_const.prodMk contDiff_id)
  injective t := injective_blend w hw ⟨zero_le_one, le_rfl⟩ t
  before p t ht := by rw [blend, cutoff_of_le (by linarith), zero_smul, add_zero]
  after p t ht := by
    rw [blend, cutoff_of_ge (by linarith), zero_smul, add_zero, Equiv.Perm.one_apply]

/-- The strands of the word, run in the middle third of the unit of time. -/
def middleTrack : Track n where
  perm := (track w).perm
  len := 1
  point p t := (track w).point p ((t - 1 / 3) * (3 * (w.length + 1)))
  len_nonneg := zero_le_one
  contDiff p := ((track w).contDiff p).comp (by fun_prop)
  injective t := (track w).injective _
  before p t ht := (track w).before p _
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  after p t ht := (track w).after p _ (by
    have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    show (w.length : ℝ) ≤ _
    nlinarith)

/-- The loops as points turning about the axis: the first coordinate is minus the logarithm of the
distance from the axis. -/
def loopSystem (hw : toPerm (ofWord w) = 1) : StrandSystem n where
  perm := 1
  point p t := (-Real.log (1 - depth w p t / 5), slotPos w p t)
  contDiff p := (ContDiff.log (contDiff_const.sub ((contDiff_depth w p).div_const 5)) fun t => by
    linarith [(abs_le.1 (abs_depth_le w p t)).2]).neg.prodMk (contDiff_slotPos w p)
  point_add_one p t := by rw [depth_add_one, slotPos_add_one]; rfl
  injective t p q h := by
    simp only [Prod.mk.injEq, neg_inj] at h
    have hp := (abs_le.1 (abs_depth_le w p t)).2
    have hq := (abs_le.1 (abs_depth_le w q t)).2
    have h' := Real.log_injOn_pos (show 0 < 1 - depth w p t / 5 by linarith)
      (show 0 < 1 - depth w q t / 5 by linarith) h.1
    exact injective_slotPos_depth hw t (Prod.ext h.2 (by linarith))

/-- The repeated track of the loops has the places of the loops in the unit of time. -/
theorem close_loopTrack_point (hw : toPerm (ofWord w) = 1) (p : Fin n) (t : ℝ) :
    ((loopTrack w hw).close 1 le_rfl one_pos).point p t = (slotPos w p t, -depth w p t) := by
  have hX : slotPos w p t = slotPos w p (Int.fract t) := by
    have h := (show Periodic (slotPos w p) 1 from slotPos_add_one w p).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h
    exact h.symm
  have hY : depth w p t = depth w p (Int.fract t) := by
    have h := (show Periodic (depth w p) 1 from depth_add_one w p).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h
    exact h.symm
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  rw [hX, hY]
  show blend w 1 (((1 : Equiv.Perm (Fin n)) ^ ⌊t⌋) p) (Int.fract t * 1) = _
  rw [one_zpow, Equiv.Perm.one_apply, mul_one]
  generalize Int.fract t = r at h0 h1
  have hv : blendTime w 1 r = wordTime w r := by rw [blendTime]; ring
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  rw [blend, hv]
  by_cases hr : 1 / 4 ≤ |Real.sin (2 * π * r)| ∨ 0 ≤ Real.cos (2 * π * r)
  · obtain ⟨e₁, e₂⟩ := eq_base_of_rest hw p hr
    have hb : (slotPos w p r, -depth w p r) = base p := by rw [e₁, e₂, neg_zero]; rfl
    rw [hb]
    by_cases hs : 1 / 4 ≤ |Real.sin (2 * π * r)|
    · rw [track_point_of_notMem w hw p, sub_self, smul_zero, add_zero]
      rcases le_abs.1 hs with hs | hs
      · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hl (by linarith))
      · exact Or.inr (le_mul_of_one_le_right hl (by linarith))
    · have hc := hr.resolve_left hs
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hs)
      have hcut : cutoff r = 0 := by
        rcases le_total r (1 / 10) with h | h
        · exact cutoff_of_le h
        rcases le_total r (1 / 4) with h' | h'
        · linarith [le_sin_of_mem h h']
        rcases le_total (9 / 10) r with h'' | h''
        · exact cutoff_of_ge h''
        rcases le_total (3 / 4) r with h₃ | h₃
        · linarith [sin_le_of_mem h₃ h'']
        · have hπ := Real.pi_pos
          have hc' := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * π * r) (by nlinarith)
            (by nlinarith)
          have hsq := Real.sin_sq_add_cos_sq (2 * π * r)
          rw [le_antisymm hc' hc] at hsq
          nlinarith
      rw [hcut, zero_smul, add_zero]
  · obtain ⟨hs, hc⟩ := not_or.1 hr
    obtain ⟨e₁, e₂⟩ := eq_strand_of_moving w p (not_le.1 hs) (not_le.1 hc)
    rw [e₁, e₂, cutoff_of_mem, one_smul, add_sub_cancel]
    · rfl
    · exact ⟨le_of_not_gt fun h => hc (cos_nonneg_of_le h0 (by linarith)),
        le_of_not_gt fun h => hc (cos_nonneg_of_ge h1 (by linarith))⟩

/-- **The loops through a pure braid** are isotopic to the link of the closed-up word when they turn
about the axis, the component through every place kept. -/
theorem isIsotopicMatching_closedLink (hw : toPerm (ofWord w) = 1) :
    (closedLink w).IsIsotopicMatching (loopSystem w hw).toLink (componentAt w)
      (loopSystem w hw).componentOf := by
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hperm : (track w).perm = 1 := by
    show (toPerm (ofWord w))⁻¹ = 1
    rw [hw, inv_one]
  -- the word run in the middle third of the unit of time
  have h₁ : (closedLink w).IsIsotopicMatching ((middleTrack w).close 1 le_rfl one_pos).toLink
      (componentAt w) ((middleTrack w).close 1 le_rfl one_pos).componentOf := by
    refine Track.isIsotopicMatching_close_of_family (T := track w) (S := middleTrack w)
      (fun u p t => (track w).point p ((1 - u) * (t * (w.length + 1)) +
        u * ((t - 1 / 3) * (3 * (w.length + 1)))))
      (fun p => ((track w).contDiff p).comp (by fun_prop)) (fun u hu p t ht => ?_)
      (fun u hu p t ht => ?_) (fun u _ t => (track w).injective _) (fun p t => by simp)
      (fun p t => by simp [middleTrack])
    · refine (track w).before p _ (add_nonpos ?_ ?_)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2])
          (mul_nonpos_of_nonpos_of_nonneg ht (by linarith))
      · exact mul_nonpos_of_nonneg_of_nonpos hu.1
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · refine (track w).after p _ ?_
      have a₁ : (w.length : ℝ) ≤ t * (w.length + 1) := by nlinarith
      have a₂ : (w.length : ℝ) ≤ (t - 1 / 3) * (3 * (w.length + 1)) := by nlinarith
      show (w.length : ℝ) ≤ _
      nlinarith [hu.1, hu.2]
  -- the word run in the time of the loops
  have h₂ : ((middleTrack w).close 1 le_rfl one_pos).toLink.IsIsotopicMatching
      ((loopTrack w hw).close 1 le_rfl one_pos).toLink
      ((middleTrack w).close 1 le_rfl one_pos).componentOf
      ((loopTrack w hw).close 1 le_rfl one_pos).componentOf := by
    refine Track.isIsotopicMatching_close_of_family (T := middleTrack w) (S := loopTrack w hw)
      (blend w) (contDiff_blend w)
      (fun u _ p t ht => by rw [blend, cutoff_of_le (by linarith), zero_smul, add_zero])
      (fun u _ p t ht => ?_) (fun u hu t => injective_blend w hw hu t) (fun p t => ?_)
      (fun p t => by rw [mul_one]; rfl)
    · rw [blend, cutoff_of_ge (by linarith), zero_smul, add_zero]
      show base p = base ((track w).perm p)
      rw [hperm, Equiv.Perm.one_apply]
    · have e : blendTime w 0 t = (t - 1 / 3) * (3 * (w.length + 1)) := by rw [blendTime]; ring
      show blend w 0 p t = (track w).point p ((t * 1 - 1 / 3) * (3 * (w.length + 1)))
      rw [mul_one, blend, e]
      by_cases ht : t ∈ Icc (1 / 5 : ℝ) (4 / 5)
      · rw [cutoff_of_mem ht, one_smul, add_sub_cancel]
      · rw [track_point_of_notMem w hw p, sub_self, smul_zero, add_zero]
        rcases lt_or_ge t (1 / 5) with h | h
        · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        · have h' : 4 / 5 < t := not_le.1 fun h' => ht ⟨h, h'⟩
          exact Or.inr (by nlinarith)
  refine (h₁.trans h₂).trans (Canon.Link.IsIsotopicMatching.symm ?_)
  -- a quarter turn of the plane of the two coordinates
  let φ : ℝ → ℝ → ℝ := fun u d => (1 - u) * -Real.log (1 - d / 5) + u * d
  have hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ d d' : ℝ, |d| ≤ 1 / 2 → |d'| ≤ 1 / 2 → φ u d = φ u d' →
      d = d' := by
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ d d' : ℝ, |d| ≤ 1 / 2 → |d'| ≤ 1 / 2 → d < d' →
        φ u d < φ u d' := fun u hu d d' hd hd' h => by
      have hlog := Real.log_lt_log (x := 1 - d' / 5) (y := 1 - d / 5)
        (by linarith [(abs_le.1 hd').2]) (by linarith)
      simp only [φ]
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [hu.2]
    intro u hu d d' hd hd' h
    rcases lt_trichotomy d d' with h' | h' | h'
    · exact absurd h (key u hu d d' hd hd' h').ne
    · exact h'
    · exact absurd h.symm (key u hu d' d hd' hd h').ne
  refine StrandSystem.isIsotopicMatching_of_family (P := loopSystem w hw)
    (Q := (loopTrack w hw).close 1 le_rfl one_pos)
    (H := fun u p t =>
      (φ u (depth w p t) * Real.cos (u * (π / 2)) + slotPos w p t * Real.sin (u * (π / 2)),
        slotPos w p t * Real.cos (u * (π / 2)) - φ u (depth w p t) * Real.sin (u * (π / 2))))
    (fun p => ?_) (fun u _ p t => ?_) (fun u hu t p q h => ?_) (fun p t => ?_) (fun p t => ?_) rfl
  · have hX := (contDiff_slotPos w p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hY := (contDiff_depth w p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.1 (depth w p x.2) :=
      ((contDiff_const.sub contDiff_fst).mul
        (ContDiff.log (contDiff_const.sub (hY.div_const 5)) fun x hx => by
          rw [comp_apply] at hx
          linarith [(abs_le.1 (abs_depth_le w p x.2)).2]).neg).add (contDiff_fst.mul hY)
    have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.cos (x.1 * (π / 2)) := by fun_prop
    have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (x.1 * (π / 2)) := by fun_prop
    exact ((hf.mul hc).add (hX.mul hs)).prodMk ((hX.mul hc).sub (hf.mul hs))
  · rw [depth_add_one, slotPos_add_one]
    rfl
  · simp only [Prod.mk.injEq] at h
    have hsq := Real.sin_sq_add_cos_sq (u * (π / 2))
    have e₁ : φ u (depth w p t) = φ u (depth w q t) := by
      linear_combination Real.cos (u * (π / 2)) * h.1 - Real.sin (u * (π / 2)) * h.2 -
        (φ u (depth w p t) - φ u (depth w q t)) * hsq
    have e₂ : slotPos w p t = slotPos w q t := by
      linear_combination Real.sin (u * (π / 2)) * h.1 + Real.cos (u * (π / 2)) * h.2 -
        (slotPos w p t - slotPos w q t) * hsq
    exact injective_slotPos_depth hw t
      (Prod.ext e₂ (hφ u hu _ _ (abs_depth_le w p t) (abs_depth_le w q t) e₁))
  · simp [φ, loopSystem]
  · rw [close_loopTrack_point]
    simp [φ]

end Published2.Links.PureBraidClosure

end
