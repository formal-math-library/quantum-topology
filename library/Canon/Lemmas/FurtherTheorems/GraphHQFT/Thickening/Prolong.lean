/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Splice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Thick boxes continued beyond their ends

A thick box goes on beyond some of its ends in other thick boxes.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.prolonged`: the longer box.
* `FurtherTheorems.GraphHQFT.Thickening.HasTails`: a thick box with its continuations.
* `FurtherTheorems.GraphHQFT.Thickening.IsStretch`: functions that stretch the unit interval.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.HasTails.isThick`: the longer box is thick.
-/

open Set Filter Topology RibbonGraphB MonotoneInterpolation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within couponOrientation mem_interior_within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F E : Set Bool} {B : ℝ × ℝ × ℝ → W.W}
  {T : Bool → ℝ × ℝ × ℝ → W.W}

theorem inward_eq_zero_iff {e : Bool} {t : ℝ} : inward e t = 0 ↔ t = level e := by
  cases e
  exacts [Iff.rfl, sub_eq_zero.trans eq_comm]

theorem inward_injective (e : Bool) : Function.Injective (inward e) := by
  cases e <;> simp [inward, Function.Injective]

theorem inward_nonneg {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (e : Bool) : 0 ≤ inward e p.2.1 := by
  cases e
  exacts [hp.2.1.1, sub_nonneg.2 hp.2.1.2]

/-- A regular map embeds a neighbourhood of a point that is not at one of the levels. -/
theorem exists_isThickOn {f : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ} (hf : IsRegularAt f p)
    (hp : ∀ e ∈ F, 0 < inward e p.2.1) : ∃ U ∈ 𝓝 p, IsThickOn W F f U := by
  obtain ⟨hf, ho⟩ := hf
  have hl : ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q := by
    obtain ⟨Φ, hp, hΦ⟩ := hf
    exact mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩
  have ht : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ e, e ∈ F → 0 < inward e q.2.1 := by
    refine eventually_all.2 fun e => ?_
    by_cases he : e ∈ F
    · have hc : Continuous fun q : ℝ × ℝ × ℝ => inward e q.2.1 := by
        cases e <;> simp only [inward, cond_true, cond_false] <;> fun_prop
      exact mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds (hp e he)) fun q hq _ => hq
    · exact Eventually.of_forall fun q h => (he h).elim
  have ho := ho.eventually (hf.contMDiffAt.of_le (by simp))
  obtain ⟨Φ, hp, hΦ⟩ := hf
  refine ⟨Φ.source ∩ {q | (IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q ∧
    ∀ e, e ∈ F → 0 < inward e q.2.1) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
        (-W.orientation.toOrientation) f q}, inter_mem (Φ.open_source.mem_nhds hp)
          ((hl.and ht).and ho), ?_, ?_, ?_⟩
  · exact fun q hq => hq.1.2.1.1.contMDiffAt.contMDiffWithinAt
  · rintro q ⟨⟨hq, -⟩, -⟩ q' ⟨⟨hq', -⟩, -⟩ e
    exact Φ.injOn hq hq' (by rwa [← hΦ hq, ← hΦ hq'])
  · rintro q ⟨⟨-, ⟨hq, hqF'⟩, hqo⟩, hqF⟩
    have hb := (hq.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hi : f q ∈ (𝓡∂ (2 + 1)).interior W.W :=
      hq.contMDiffAt.mdifferentiableAt (by simp) |>.isInteriorPoint_of_surjective_mfderiv hb.2
        BoundarylessManifold.isInteriorPoint
    have hlevel : ∀ e ∈ F, q.2.1 ≠ level e := fun e he h => by
      have := hqF' e he
      rw [h] at this
      cases e <;> simp [inward, level] at this
    refine ⟨?_, iff_of_false ?_ fun ⟨e, he, h⟩ => hlevel e he h, fun _ => hqo⟩
    · rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (mem_interior_within hqF hlevel))]
      exact hb.1
    · rw [← ModelWithCorners.compl_interior]
      exact fun h => h hi

theorem inward_not (e : Bool) (t : ℝ) : inward (!e) t = 1 - inward e t := by
  cases e <;> simp [inward]

/-- The function `v` **stretches the unit interval** by a sixth beyond its ends in `E`.  It is
increasing and keeps the halves next to the other ends. -/
structure IsStretch (E : Set Bool) (v : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ v
  deriv_pos : ∀ t, 0 < deriv v t
  inward_level : ∀ e ∈ E, inward e (v (level e)) = -(1 / 6)
  eq_self : ∀ t, (∀ e ∈ E, 1 / 2 ≤ inward e t) → v t = t

theorem exists_isStretch (E : Set Bool) : ∃ v, IsStretch E v := by
  classical
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let a : ℝ := if true ∈ E then 1 / 6 else 0
  let b : ℝ := if false ∈ E then 1 / 6 else 0
  have ha : 0 ≤ a := by simp only [a]; split_ifs <;> norm_num
  have hb : 0 ≤ b := by simp only [b]; split_ifs <;> norm_num
  have hv : ∀ t, HasDerivAt (fun t => t + a * switch (1 / 2) 1 t - b * (1 - switch 0 (1 / 2) t))
      (1 + a * deriv (switch (1 / 2) 1) t - b * (0 - deriv (switch 0 (1 / 2)) t)) t := fun t =>
    ((hasDerivAt_id t).add ((hasDerivAt_of_contDiff (contDiff_switch _ _) t).const_mul a)).sub
      (((hasDerivAt_const t 1).sub (hasDerivAt_of_contDiff (contDiff_switch _ _) t)).const_mul b)
  have h₂ : ∀ t ≤ (1 / 2 : ℝ), switch (1 / 2) 1 t = 0 := fun t => switch_of_le h₁
  have h₃ : ∀ t ≥ (1 / 2 : ℝ), switch 0 (1 / 2) t = 1 := fun t => switch_of_ge h₀
  refine ⟨fun t => t + a * switch (1 / 2) 1 t - b * (1 - switch 0 (1 / 2) t), ?_, fun t => ?_,
    fun e he => ?_, fun t ht => ?_⟩
  · exact (contDiff_id.add (contDiff_const.mul (contDiff_switch _ _))).sub
      (contDiff_const.mul (contDiff_const.sub (contDiff_switch _ _)))
  · rw [(hv t).deriv]
    have := mul_nonneg ha (deriv_switch_nonneg h₁ t)
    have := mul_nonneg hb (deriv_switch_nonneg h₀ t)
    linarith
  · cases e
    · simp only [level, inward, cond_false, h₂ 0 h₀.le, switch_of_le h₀ le_rfl, b, if_pos he,
        Bool.false_eq_true, if_false]
      ring
    · simp only [level, inward, cond_true, h₃ 1 h₁.le, switch_of_ge h₁ le_rfl, a, if_pos he,
        if_true]
      ring
  · have ha : a * switch (1 / 2) 1 t = 0 := by
      by_cases he : true ∈ E
      · have : 1 / 2 ≤ 1 - t := ht _ he
        rw [h₂ t (by linarith), mul_zero]
      · simp [a, he]
    have hb : b * (1 - switch 0 (1 / 2) t) = 0 := by
      by_cases he : false ∈ E
      · rw [h₃ t (ht _ he), sub_self, mul_zero]
      · simp [b, he]
    simp only [ha, hb, add_zero, sub_zero]

namespace IsStretch

variable {v : ℝ → ℝ} (hv : IsStretch E v)

include hv

theorem strictMono : StrictMono v :=
  strictMono_of_deriv_pos hv.deriv_pos

theorem inward_le_inward_iff {e : Bool} {t t' : ℝ} :
    inward e (v t) ≤ inward e (v t') ↔ inward e t ≤ inward e t' := by
  cases e
  exacts [hv.strictMono.le_iff_le,
    by simp only [inward, cond_true, sub_le_sub_iff_left, hv.strictMono.le_iff_le]]

theorem half : v (1 / 2) = 1 / 2 :=
  hv.eq_self _ fun e _ => by cases e <;> norm_num [inward]

/-- The half next to another end is kept. -/
theorem eq_self_of_notMem {e : Bool} (he : e ∉ E) {t : ℝ} (ht : inward e t ≤ 1 / 2) : v t = t :=
  hv.eq_self t fun e' he' => by
    obtain rfl : e' = !e := by
      cases e <;> cases e' <;> simp_all
    rw [inward_not]
    linarith

end IsStretch

/-- The box `B`, continued beyond its ends by the boxes `T false` and `T true`. -/
def prolonged (B : ℝ × ℝ × ℝ → W.W) (T : Bool → ℝ × ℝ × ℝ → W.W) (p : ℝ × ℝ × ℝ) : W.W :=
  if p.2.1 < 0 then T false p else if 1 < p.2.1 then T true p else B p

theorem prolonged_of_mem {p : ℝ × ℝ × ℝ} (h : ∀ e, 0 ≤ inward e p.2.1) : prolonged B T p = B p := by
  have h₀ : 0 ≤ p.2.1 := h false
  have h₁ : 0 ≤ 1 - p.2.1 := h true
  rw [prolonged, if_neg h₀.not_gt, if_neg (by linarith)]

theorem prolonged_of_neg {e : Bool} {p : ℝ × ℝ × ℝ} (h : inward e p.2.1 < 0) :
    prolonged B T p = T e p := by
  cases e
  · exact if_pos h
  · have h : 1 - p.2.1 < 0 := h
    rw [prolonged, if_neg (by linarith), if_pos (by linarith)]

theorem continuous_inward (e : Bool) : Continuous fun p : ℝ × ℝ × ℝ => inward e p.2.1 := by
  cases e <;> simp only [inward, cond_true, cond_false] <;> fun_prop

/-- Near its own points the longer box is the given one, also at an end where both agree. -/
theorem prolonged_eventuallyEq {p : ℝ × ℝ × ℝ} (h : ∀ e, 0 ≤ inward e p.2.1)
    (hT : ∀ e, inward e p.2.1 = 0 → T e =ᶠ[𝓝 p] B) : prolonged B T =ᶠ[𝓝 p] B := by
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ e, 0 < inward e q.2.1 ∨ T e q = B q := eventually_all.2 fun e => by
    rcases (h e).eq_or_lt' with he | he
    · exact (hT e he).mono fun q hq => .inr hq
    · exact ((isOpen_Ioi.preimage (continuous_inward e)).eventually_mem he).mono fun q hq => .inl hq
  filter_upwards [h₁] with q hq
  by_cases h₂ : ∀ e, 0 ≤ inward e q.2.1
  · exact prolonged_of_mem h₂
  · push Not at h₂
    obtain ⟨e, he⟩ := h₂
    exact (prolonged_of_neg he).trans ((hq e).resolve_left he.le.not_gt)

theorem prolonged_eventuallyEq_tail {e : Bool} {p : ℝ × ℝ × ℝ} (h : inward e p.2.1 < 0) :
    prolonged B T =ᶠ[𝓝 p] T e :=
  ((isOpen_Iio.preimage (continuous_inward e)).eventually_mem h).mono fun _ hq =>
    prolonged_of_neg hq

/-- **Continuations of a thick box**: beyond its ends in `E` the box `B` goes on for a sixth of its
length in the boxes `T e`. -/
structure HasTails (B : ℝ × ℝ × ℝ → W.W) (E : Set Bool) (T : Bool → ℝ × ℝ × ℝ → W.W) : Prop where
  eq_of_notMem : ∀ e ∉ E, T e = B
  isRegularAt : ∀ e ∈ E, ∀ p ∈ column, inward e p.2.1 ∈ Icc (-(1 / 6)) 0 → IsRegularAt (T e) p
  eventually_eq : ∀ e ∈ E, ∀ p ∈ column, inward e p.2.1 = 0 → T e =ᶠ[𝓝 p] B
  injOn : InjOn (prolonged B T) {p ∈ column | ∀ e, (e ∈ E → -(1 / 6) ≤ inward e p.2.1) ∧
    (e ∉ E → 0 ≤ inward e p.2.1)}

namespace HasTails

variable (h : HasTails B E T)

include h

/-- Near the points of the given box, up to its ends, the longer box is the given one. -/
theorem eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (h₀ : ∀ e, 0 ≤ inward e p.2.1) :
    prolonged B T =ᶠ[𝓝 p] B :=
  prolonged_eventuallyEq h₀ fun e he => by
    by_cases hm : e ∈ E
    · exact h.eventually_eq e hm p hp he
    · rw [h.eq_of_notMem e hm]

/-- The longer box is regular. -/
theorem isRegularAt_prolonged (hB : IsThick W F B) {p : ℝ × ℝ × ℝ} (hp : p ∈ column)
    (hF : ∀ e ∈ F, 0 < inward e p.2.1) (hE : ∀ e ∈ E, -(1 / 6) ≤ inward e p.2.1)
    (hE' : ∀ e ∉ E, 0 ≤ inward e p.2.1) : IsRegularAt (prolonged B T) p := by
  by_cases h₀ : ∀ e, 0 ≤ inward e p.2.1
  · obtain ⟨η, hη, -, hr⟩ := exists_isRegularAt hB
    have h₂ : 0 ≤ p.2.1 := h₀ false
    have h₃ : 0 ≤ 1 - p.2.1 := h₀ true
    exact (hr p ⟨hp, ⟨by linarith, by linarith⟩, hF false, fun h => sub_pos.1 (hF true h)⟩).congr
      (h.eventuallyEq hp h₀)
  · push Not at h₀
    obtain ⟨e, he⟩ := h₀
    have hm : e ∈ E := by_contra fun hm => he.not_ge (hE' e hm)
    exact (h.isRegularAt e hm p hp ⟨hE e hm, he.le⟩).congr (prolonged_eventuallyEq_tail he)

/-- **The longer box is thick.** -/
theorem isThick (hB : IsThick W F B) (hFE : Disjoint F E) {v : ℝ → ℝ} (hv : IsStretch E v) :
    IsThick W F (prolonged B T ∘ lift v) := by
  have hm := hv.strictMono
  have hcol : ∀ {p : ℝ × ℝ × ℝ}, p ∈ box → lift v p ∈ column := fun hp => ⟨hp.1, trivial, hp.2.2⟩
  have hle : ∀ {p : ℝ × ℝ × ℝ}, p ∈ box → ∀ e, inward e (v (level e)) ≤ inward e (v p.2.1) :=
    fun hp e => hv.inward_le_inward_iff.2
      ((inward_eq_zero_iff.2 rfl).trans_le (inward_nonneg hp e))
  have hl : ∀ e ∉ E, v (level e) = level e := fun e he =>
    hv.eq_self_of_notMem he (by rw [inward_eq_zero_iff.2 rfl]; norm_num)
  have hdom : ∀ p ∈ box, ∀ e, (e ∈ E → -(1 / 6) ≤ inward e (v p.2.1)) ∧
      (e ∉ E → 0 ≤ inward e (v p.2.1)) := fun p hp e =>
    ⟨fun he => (hv.inward_level e he).symm.trans_le (hle hp e), fun he => by
      have := hle hp e
      rwa [hl e he, inward_eq_zero_iff.2 rfl] at this⟩
  refine isThick_of_nhds (fun p hp q hq e => ?_) fun p hp => ?_
  · have h₁ := h.injOn ⟨hcol hp, hdom p hp⟩ ⟨hcol hq, hdom q hq⟩ e
    simp only [lift, Prod.mk.injEq, hm.injective.eq_iff] at h₁
    exact Prod.ext h₁.1 (Prod.ext h₁.2.1 h₁.2.2)
  · by_cases hF : ∃ e ∈ F, p.2.1 = level e
    · obtain ⟨e, he, hpe⟩ := hF
      have heE : e ∉ E := disjoint_left.1 hFE he
      have h₁ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, lift v q = q := by
        have : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, inward e q.2.1 < 1 / 2 :=
          (isOpen_Iio.preimage (continuous_inward e)).eventually_mem
            (show inward e p.2.1 < 1 / 2 by rw [hpe, inward_eq_zero_iff.2 rfl]; norm_num)
        filter_upwards [this] with q hq
        exact Prod.ext rfl (Prod.ext (hv.eq_self_of_notMem heE hq.le) rfl)
      refine exists_nhds_of_isThick hB hp ?_ fun _ _ => Iff.rfl
      filter_upwards [h₁, h.eventuallyEq ⟨hp.1, trivial, hp.2.2⟩ (inward_nonneg hp)] with q hq hq'
      exact (congrArg _ hq).trans hq'
    · push Not at hF
      refine exists_isThickOn (IsRegularAt.comp (f := prolonged B T) (h.isRegularAt_prolonged hB
        (hcol hp) (fun e he => ?_) (fun e he => (hdom p hp e).1 he) fun e he => (hdom p hp e).2 he)
          (contDiff_lift hv.contDiff) ?_) fun e he => ?_
      · have h₁ := (hle hp e).lt_of_ne fun h => hF e he (hm.injective (inward_injective e h)).symm
        rwa [hl e (disjoint_left.1 hFE he), inward_eq_zero_iff.2 rfl] at h₁
      · rw [det_fderiv_lift hv.contDiff]
        exact hv.deriv_pos _
      · exact (inward_nonneg hp e).lt_of_ne' fun h => hF e he (inward_eq_zero_iff.1 h)

end HasTails

end FurtherTheorems.GraphHQFT.Thickening

end
