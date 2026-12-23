/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover

/-!
# The copies of the rectangle of a coupon

The rectangle of a coupon less the holes of its slots has a copy towards the inputs and one
towards the outputs.  A copy covers half of the surface of the box of the coupon and, about each
hole, the tube round half of the box of an arc.  The formula needs only maps of these boxes into a
space that fit together at the ports.

## Main definitions

* `FurtherTheorems.GraphHQFT.halfBox`: the half of the box of an arc next to its start or its end.
* `FurtherTheorems.GraphHQFT.sheetMap`: the point under a point of a copy.

## Main results

* `FurtherTheorems.GraphHQFT.continuousOn_sheetMap`: the formula is continuous.
-/

open Set Complex
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FieldTheoryResults.CutExterior

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {Y : Type*} {r : ℕ} (hr : 0 < r) (f : ℝ × ℝ × ℝ → Y) (h : Fin r → ℝ × ℝ × ℝ → Y)
  (b : Bool)

/-- The half `t ≥ 1 / 2` of the box, next to the start of an arc (`false`), or the half `t ≤ 1 / 2`,
next to its end (`true`). -/
def halfBox (b : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ box ∧ cond b (p.2.1 ≤ 1 / 2) (1 / 2 ≤ p.2.1)}

theorem tubeBox_mem_halfBox {o : ℂ} (h₀ : 1 / 20 ≤ ‖o‖) (h₁ : ‖o‖ ≤ 1 / 20 + stripWidth / 2) :
    tubeBox b o ∈ halfBox b := by
  refine ⟨tubeBox_mem b h₀ h₁, ?_⟩
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  cases b <;> simp only [tubeBox, sheetSign, cond_true, cond_false, hw] <;> linarith

open scoped Classical in
/-- **The point under a point of a copy of the rectangle of a coupon**, for the map `f` of its box
and the maps `h` of the boxes of the arcs at its slots. -/
def sheetMap (z : ℂ) : Y :=
  if H : ∃ j : Fin r, ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2 then
    h H.choose (tubeBox b (z - (H.choose : ℕ)))
  else f (pushBox hr (narrowed r z, sheetSign b * (couponRamp r (narrowed r z) / 8)))

theorem sheetMap_of_lt {z : ℂ} {j : Fin r} (hj : ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2) :
    sheetMap hr f h b z = h j (tubeBox b (z - (j : ℕ))) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have H : ∃ j : Fin r, ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2 := ⟨j, hj⟩
  rw [sheetMap, dif_pos H, slot_eq_of_near (i := H.choose) (j := j)
    (H.choose_spec.trans (by rw [hw]; norm_num)) (hj.le.trans (by rw [hw]; norm_num))]

theorem sheetMap_of_forall_le {z : ℂ} (hz : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    sheetMap hr f h b z =
      f (pushBox hr (narrowed r z, sheetSign b * (couponRamp r (narrowed r z) / 8))) :=
  dif_neg fun ⟨j, hj⟩ => (hz j).not_gt hj

/-- The boxes of the arcs continue that of the coupon at its ports. -/
def IsJoined : Prop :=
  ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    h j (s, cond b 0 1, z) = f (portPlace r j s, cond b 1 0, z)

variable {f h b}

/-- Where a tube meets the coupon the narrowed rectangle is on the edge of a hole. -/
theorem pushBox_narrowed_of_eq (b : Bool) {z : ℂ} {j : Fin r}
    (hj : ‖z - (j : ℕ)‖ = 1 / 20 + stripWidth / 2) :
    pushBox hr (narrowed r z, sheetSign b * (couponRamp r (narrowed r z) / 8)) =
      (portPlace r j (tubeBox b (z - (j : ℕ))).1, cond b 1 0, (tubeBox b (z - (j : ℕ))).2.2) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  set o := z - (j : ℕ) with ho
  have hpos : (0 : ℝ) < ‖o‖ := by rw [hj, hw]; norm_num
  have hn : ‖narrowScale o • o‖ = 1 / 20 := by
    rw [norm_narrowScale_smul hj.ge, hj]
    ring
  have hsc : 0 < narrowScale o := div_pos (by rw [hj, hw]; norm_num) hpos
  have hz : narrowed r z = (j : ℕ) + narrowScale o • o :=
    narrowed_of_near (by rw [← ho, hj, hw]; norm_num)
  have hR : couponRamp r (narrowed r z) = 1 :=
    couponRamp_eq_one j (by rw [hz, add_sub_cancel_left, hn]; norm_num)
  rw [hR, hz, pushBox_apply, localPush_disc hr j hn (abs_sheetSign_mul b (by norm_num)),
    squared_smul hsc, couponBox_slot hr]
  simp only [tubeBox]
  cases b <;> norm_num [sheetSign]

theorem sheetMap_of_le (hj : IsJoined f h b) {z : ℂ} {j : Fin r} (h₀ : 1 / 20 ≤ ‖z - (j : ℕ)‖)
    (h₁ : ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    sheetMap hr f h b z = h j (tubeBox b (z - (j : ℕ))) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rcases h₁.lt_or_eq with h₁ | h₁
  · exact sheetMap_of_lt hr f h b h₁
  have hfar : ∀ i : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (i : ℕ)‖ := fun i => by
    by_contra hi
    rw [not_le] at hi
    obtain rfl : i = j := slot_eq_of_near (hi.trans (by rw [hw]; norm_num))
      (h₁.le.trans (by rw [hw]; norm_num))
    exact hi.ne h₁
  obtain ⟨m₁, -, m₃⟩ := tubeBox_mem b h₀ h₁.le
  rw [sheetMap_of_forall_le hr f h b hfar, pushBox_narrowed_of_eq hr b h₁, ← hj j _ m₁ _ m₃]
  refine congrArg (h j) (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [tubeBox, h₁, hw]
  cases b <;> norm_num [sheetSign]

/-! ### The formula is continuous -/

theorem isClosed_couponPage (r : ℕ) : IsClosed (couponPage r) := by
  refine (isClosed_Icc.preimage continuous_re).inter
    ((isClosed_le (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).inter ?_)
  show IsClosed {z : ℂ | ∀ j : Fin r, 1 / 20 ≤ ‖z - (j : ℕ)‖}
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)

/-- The rectangle less the near halves of the strips. -/
def farPage (r : ℕ) : Set ℂ :=
  {z | z ∈ couponPage r ∧ ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖}

theorem isClosed_farPage (r : ℕ) : IsClosed (farPage r) := by
  refine (isClosed_couponPage r).inter ?_
  show IsClosed {z : ℂ | ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖}
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)

/-- The narrowing is continuous. -/
theorem continuousOn_narrowed (r : ℕ) : ContinuousOn (narrowed r) (farPage r) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  set P : Option (Fin r) → Set ℂ := fun o => o.elim
    (farPage r ∩ {z | ∀ j : Fin r, 1 / 16 ≤ ‖z - (j : ℕ)‖})
    fun j => farPage r ∩ {z | ‖z - (j : ℕ)‖ ≤ 1 / 16} with hP
  have hcov : farPage r = ⋃ o, P o := by
    refine subset_antisymm (fun z hz => mem_iUnion.2 ?_) (iUnion_subset fun o => ?_)
    · by_cases h : ∀ j : Fin r, 1 / 16 ≤ ‖z - (j : ℕ)‖
      · exact ⟨none, hz, h⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact ⟨some j, hz, hj.le⟩
    · rcases o with _ | j <;> exact inter_subset_left
  rw [hcov]
  refine (locallyFinite_of_finite P).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · rcases o with _ | j
    · refine (isClosed_farPage r).inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    · exact (isClosed_farPage r).inter (isClosed_le (by fun_prop) continuous_const)
  rcases o with _ | j
  · refine continuousOn_id.congr fun z hz => ?_
    by_cases h : ∀ j : Fin r, 1 / 16 < ‖z - (j : ℕ)‖
    · exact narrowed_of_far h
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have e : ‖z - (j : ℕ)‖ = 1 / 16 := le_antisymm hj (hz.2 j)
      rw [narrowed_of_near hj, narrowScale, e, hw]
      norm_num
  · have hne : ∀ z ∈ P (some j), ‖z - (j : ℕ)‖ ≠ 0 := fun z hz => by
      have := hz.1.2 j
      rw [hw] at this
      linarith
    refine ContinuousOn.congr (f := fun z : ℂ => ((j : ℕ) : ℂ) + narrowScale (z - (j : ℕ)) •
      (z - (j : ℕ))) ?_ fun z hz => narrowed_of_near hz.2
    refine continuousOn_const.add (ContinuousOn.smul
      (f := fun z : ℂ => narrowScale (z - (j : ℕ))) ?_ (by fun_prop))
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne

theorem pushBox_narrowed_mem (b : Bool) {z : ℂ} (hz : z ∈ farPage r) :
    pushBox hr (narrowed r z, sheetSign b * (couponRamp r (narrowed r z) / 8)) ∈ box := by
  obtain ⟨h₁, -⟩ := narrowed_spec hz.1 hz.2
  refine (pushBox_mem_box_iff hr _).2 ⟨⟨h₁.1, h₁.2.1⟩, ?_⟩
  show 8 * |sheetSign b * (couponRamp r (narrowed r z) / 8)| ≤ _
  rw [abs_sheetSign_mul b (by linarith [(couponRamp_mem r (narrowed r z)).1])]
  linarith

/-- The place in the tube is continuous. -/
theorem continuousOn_tubeBox (b : Bool) : ContinuousOn (tubeBox b) {0}ᶜ := by
  have hre := continuous_re.comp_continuousOn continuousOn_squared
  have him := continuous_im.comp_continuousOn continuousOn_squared
  exact (continuousOn_const.add (continuousOn_const.mul hre)).prodMk
    ((continuousOn_const.add (continuousOn_const.mul ((by fun_prop : Continuous fun o : ℂ =>
      (‖o‖ - 1 / 20) / stripWidth).continuousOn))).prodMk (continuousOn_const.mul him))

/-- **The formula is continuous.** -/
theorem continuousOn_sheetMap [TopologicalSpace Y] (hf : ContinuousOn f box)
    (hh : ∀ j, ContinuousOn (h j) (halfBox b)) (hj : IsJoined f h b) :
    ContinuousOn (sheetMap hr f h b) (couponPage r) := by
  set P : Option (Fin r) → Set ℂ := fun o => o.elim (farPage r)
    fun j => couponPage r ∩ {z | ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2} with hP
  have hcov : couponPage r = ⋃ o, P o := by
    refine subset_antisymm (fun z hz => mem_iUnion.2 ?_) (iUnion_subset fun o => ?_)
    · by_cases h : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖
      · exact ⟨none, hz, h⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact ⟨some j, hz, hj.le⟩
    · rcases o with _ | j <;> exact inter_subset_left
  rw [hcov]
  refine (locallyFinite_of_finite P).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · rcases o with _ | j
    · exact isClosed_farPage r
    · exact (isClosed_couponPage r).inter (isClosed_le (by fun_prop) continuous_const)
  rcases o with _ | j
  · refine ContinuousOn.congr ?_ fun z hz => sheetMap_of_forall_le hr f h b hz.2
    refine hf.comp ((pushBox hr).continuous.comp_continuousOn ?_) fun z hz =>
      pushBox_narrowed_mem hr b hz
    exact (continuousOn_narrowed r).prodMk (continuousOn_const.mul
      (((continuous_couponRamp r).comp_continuousOn (continuousOn_narrowed r)).div_const 8))
  · refine ContinuousOn.congr ?_ fun z hz => sheetMap_of_le hr hj (hz.1.2.2 j) hz.2
    refine (hh j).comp ((continuousOn_tubeBox b).comp (by fun_prop) fun z hz e => ?_)
      fun z hz => tubeBox_mem_halfBox b (hz.1.2.2 j) hz.2
    have := hz.1.2.2 j
    rw [show z - (j : ℕ) = 0 from e, norm_zero] at this
    linarith

end FurtherTheorems.GraphHQFT

end
