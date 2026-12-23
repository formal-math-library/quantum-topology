/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parts of thick arcs

The box of an arc is divided in two parts and a small coupon between them.  Each part keeps its end
of the arc and narrows towards the coupon, which it continues straight.

## Main definitions

* `FurtherTheory.GraphHQFT.part`: the parts of a box.
* `FurtherTheory.GraphHQFT.plate`: the coupon between them.

## Main results

* `FurtherTheory.GraphHQFT.IsThick.comp_part`, `IsThick.comp_plate`: they are thick strata.
* `FurtherTheory.GraphHQFT.part_eq_plate`: the parts continue the coupon.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

/-- The box with the width `v t` and the height `h t` at the level `t`. -/
def reshape (v h : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + v p.2.1 * (p.1 - 1 / 2), h p.2.1, p.2.2)

theorem det_fderiv_reshape {v h : ℝ → ℝ} (hv : Differentiable ℝ v) (hh : Differentiable ℝ h)
    (p : ℝ × ℝ × ℝ) : (fderiv ℝ (reshape v h) p).det = v p.2.1 * deriv h p.2.1 := by
  have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have H := (((hv p.2.1).hasDerivAt.hasFDerivAt.comp p ht).mul
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).sub_const (1 / 2)) |>.const_add
      (1 / 2)).prodMk (((hh p.2.1).hasDerivAt.hasFDerivAt.comp p ht).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p hasFDerivAt_snd))
  have H' : HasFDerivAt (reshape v h) _ p := H
  rw [H'.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

/-- The smooth transition from `0` before `1 / 10` to `1` after `2 / 5`. -/
def ramp (t : ℝ) : ℝ :=
  Real.smoothTransition ((10 * t - 1) / 3)

theorem ramp_of_le {t : ℝ} (h : t ≤ 1 / 10) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_of_ge {t : ℝ} (h : 2 / 5 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem monotone_ramp : Monotone ramp := fun s t h =>
  Real.smoothTransition.monotone (by linarith)

/-- The height of the lower part of an arc: it is kept near `0` and runs slowly near `1`. -/
def rise (t : ℝ) : ℝ :=
  t + ramp t * (23 / 60 - 9 / 10 * t)

theorem rise_of_le {t : ℝ} (h : t ≤ 1 / 10) : rise t = t := by
  simp [rise, ramp_of_le h]

theorem rise_of_ge {t : ℝ} (h : 2 / 5 ≤ t) : rise t = 29 / 60 + 1 / 10 * (t - 1) := by
  rw [rise, ramp_of_ge h]
  ring

theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  have := contDiff_ramp
  unfold rise
  fun_prop

theorem deriv_rise_pos (t : ℝ) : 0 < deriv rise t := by
  rcases lt_or_ge (2 / 5) t with h | h
  · have he : rise =ᶠ[𝓝 t] fun t => 29 / 60 + 1 / 10 * (t - 1) :=
      (lt_mem_nhds h).mono fun t ht => rise_of_ge ht.le
    rw [he.deriv_eq]
    simp
  · have hd : HasDerivAt rise (1 + (deriv ramp t * (23 / 60 - 9 / 10 * t) +
        ramp t * (-(9 / 10 * 1)))) t :=
      (hasDerivAt_id t).add (((contDiff_ramp.differentiable (by simp)) t).hasDerivAt.mul
        (((hasDerivAt_id t).const_mul _).const_sub _))
    rw [hd.deriv]
    have h₁ : 0 ≤ deriv ramp t := monotone_ramp.deriv_nonneg
    have h₂ : ramp t ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_nonneg h₁ (by linarith : 0 ≤ 23 / 60 - 9 / 10 * t)]

theorem strictMono_rise : StrictMono rise :=
  strictMono_of_deriv_pos deriv_rise_pos

theorem rise_zero : rise 0 = 0 :=
  rise_of_le (by norm_num)

theorem rise_one : rise 1 = 29 / 60 := by
  rw [rise_of_ge (by norm_num)]
  norm_num

/-- The level `t`, counted from the end `e`. -/
def fromEnd (e : Bool) (t : ℝ) : ℝ :=
  if e then 1 - t else t

theorem fromEnd_fromEnd (e : Bool) (t : ℝ) : fromEnd e (fromEnd e t) = t := by
  cases e <;> simp [fromEnd]

theorem fromEnd_eq_zero_iff {e : Bool} {t : ℝ} : fromEnd e t = 0 ↔ t = level e := by
  cases e
  · simp [fromEnd, level]
  · simp only [fromEnd, level, if_true, sub_eq_zero]
    exact eq_comm

theorem fromEnd_eq_one_iff {e : Bool} {t : ℝ} : fromEnd e t = 1 ↔ t = level !e := by
  cases e <;> simp [fromEnd, level]

theorem fromEnd_mem {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fromEnd e t ∈ Icc (0 : ℝ) 1 := by
  cases e
  exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩]

theorem contDiff_fromEnd (e : Bool) : ContDiff ℝ ∞ (fromEnd e) := by
  cases e
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

/-- The height of the part of an arc that keeps its end `e`. -/
def partHeight (e : Bool) (t : ℝ) : ℝ :=
  fromEnd e (rise (fromEnd e t))

/-- The width of this part at the level `t`.  At the other end it is `w / 3`. -/
def partWidth (w : ℝ) (e : Bool) (t : ℝ) : ℝ :=
  1 - (1 - w / 3) * ramp (fromEnd e t)

/-- The part of an arc that keeps its end `e`. -/
def part (w : ℝ) (e : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  reshape (partWidth w e) (partHeight e)

theorem deriv_partHeight_pos (e : Bool) (t : ℝ) : 0 < deriv (partHeight e) t := by
  cases e
  · exact deriv_rise_pos t
  · have hd : HasDerivAt (partHeight true) (-(deriv rise (1 - t) * -1)) t :=
      (((contDiff_rise.differentiable (by simp)) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub 1)).const_sub 1
    rw [hd.deriv]
    simpa using deriv_rise_pos (1 - t)

theorem contDiff_partHeight (e : Bool) : ContDiff ℝ ∞ (partHeight e) :=
  (contDiff_fromEnd e).comp (contDiff_rise.comp (contDiff_fromEnd e))

theorem contDiff_partWidth (w : ℝ) (e : Bool) : ContDiff ℝ ∞ (partWidth w e) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_ramp.comp (contDiff_fromEnd e)))

theorem strictMono_partHeight (e : Bool) : StrictMono (partHeight e) :=
  strictMono_of_deriv_pos (deriv_partHeight_pos e)

theorem partWidth_mem {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (e : Bool) (t : ℝ) :
    partWidth w e t ∈ Ioc (0 : ℝ) 1 := by
  have h₀ : 0 ≤ ramp (fromEnd e t) := Real.smoothTransition.nonneg _
  have h₁ : ramp (fromEnd e t) ≤ 1 := Real.smoothTransition.le_one _
  have h₂ := hw.1
  have h₃ := hw.2
  unfold partWidth
  constructor <;> nlinarith

/-- Near its end the part is the arc. -/
theorem part_of_le {w : ℝ} {e : Bool} {p : ℝ × ℝ × ℝ} (h : fromEnd e p.2.1 ≤ 1 / 10) :
    part w e p = p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp [part, reshape, partWidth, ramp_of_le h]
  · simp [part, reshape, partHeight, rise_of_le h, fromEnd_fromEnd]

/-- At its other end the part is narrow and straight. -/
theorem part_of_ge {w : ℝ} {e : Bool} {p : ℝ × ℝ × ℝ} (h : 2 / 5 ≤ fromEnd e p.2.1) :
    part w e p = (1 / 2 + w / 3 * (p.1 - 1 / 2),
      fromEnd e (29 / 60 + 1 / 10 * (fromEnd e p.2.1 - 1)), p.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp [part, reshape, partWidth, ramp_of_ge h]
  · simp [part, reshape, partHeight, rise_of_ge h]

theorem fromEnd_part (w : ℝ) (e : Bool) (p : ℝ × ℝ × ℝ) :
    fromEnd e (part w e p).2.1 = rise (fromEnd e p.2.1) :=
  fromEnd_fromEnd _ _

theorem mapsTo_part {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (e : Bool) : MapsTo (part w e) box box := by
  rintro p ⟨hs, ht, hz⟩
  have hv := partWidth_mem hw e p.2.1
  have ht' := fromEnd_mem (e := e) ht
  refine ⟨⟨?_, ?_⟩, ?_, hz⟩
  · change 0 ≤ 1 / 2 + partWidth w e p.2.1 * (p.1 - 1 / 2)
    nlinarith [hs.1, hv.1, hv.2]
  · change 1 / 2 + partWidth w e p.2.1 * (p.1 - 1 / 2) ≤ 1
    nlinarith [hs.2, hv.1, hv.2]
  · refine fromEnd_mem ⟨rise_zero.symm.trans_le (strictMono_rise.monotone ht'.1), ?_⟩
    exact (strictMono_rise.monotone ht'.2).trans (rise_one.trans_le (by norm_num))

theorem rise_lt_one {t : ℝ} (h : t < 5 / 4) : rise t < 1 :=
  (strictMono_rise h).trans_le (by rw [rise_of_ge (by norm_num)]; norm_num)

theorem part_eq_level_iff {w : ℝ} {e e' : Bool} {p : ℝ × ℝ × ℝ} (hp : fromEnd e p.2.1 < 5 / 4) :
    (part w e p).2.1 = level e' ↔ e' = e ∧ p.2.1 = level e' := by
  by_cases he : e' = e
  · subst he
    rw [← fromEnd_eq_zero_iff, fromEnd_part, ← fromEnd_eq_zero_iff, ← rise_zero,
      strictMono_rise.injective.eq_iff, rise_zero]
    simp
  · obtain rfl : e' = !e := by cases e <;> cases e' <;> simp at he ⊢
    rw [← fromEnd_eq_one_iff, fromEnd_part]
    exact iff_of_false (rise_lt_one hp).ne fun h => he h.1

theorem fromEnd_part_le (w : ℝ) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    fromEnd e (part w e p).2.1 ≤ 29 / 60 := by
  rw [fromEnd_part, ← rise_one]
  exact strictMono_rise.monotone (fromEnd_mem hp.2.1).2

/-- The part reaches the middle of the arc only in its other end. -/
theorem eq_level_of_part_mem {w : ℝ} {e : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : (part w e p).2.1 ∈ Icc (29 / 60 : ℝ) (31 / 60)) : p.2.1 = level !e := by
  rw [← fromEnd_eq_one_iff]
  have h₁ : 29 / 60 ≤ rise (fromEnd e p.2.1) := by
    rw [← fromEnd_part w]
    cases e
    exacts [h.1, by simp only [fromEnd, if_true]; linarith [h.2]]
  refine (fromEnd_mem hp.2.1).2.antisymm ?_
  rwa [← rise_one, strictMono_rise.le_iff_le] at h₁

/-- The part of a thick arc that keeps its end `e` is thick.  Its other end is in the interior. -/
theorem IsThick.comp_part (hf : IsThick W F f) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (e : Bool) :
    IsThick W {e' | e' = e ∧ e' ∈ F} (f ∘ part w e) := by
  refine hf.comp_of_det_pos (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)) ?_ (fun p => ?_)
    (mapsTo_part hw e) (V := {p | fromEnd e p.2.1 < 5 / 4}) ?_ ?_ ?_
  · have := contDiff_partWidth w e
    fun_prop
  · have := contDiff_partHeight e
    fun_prop
  · fun_prop
  · rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
    simp only [part, reshape, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, rfl⟩ := h
    obtain rfl := (strictMono_partHeight e).injective h₂
    have h₃ := mul_left_cancel₀ (partWidth_mem hw e t).1.ne' (add_left_cancel h₁)
    rw [sub_left_injective h₃]
  · rw [part, det_fderiv_reshape ((contDiff_partWidth w e).differentiable (by simp))
      ((contDiff_partHeight e).differentiable (by simp))]
    exact mul_pos (partWidth_mem hw e _).1 (deriv_partHeight_pos e _)
  · exact isOpen_lt ((contDiff_fromEnd e).continuous.comp (by fun_prop)) continuous_const
  · exact fun p hp => (fromEnd_mem hp.2.1).2.trans_lt (by norm_num)
  · rintro p ⟨hp, hp'⟩
    have hp : fromEnd e p.2.1 < 5 / 4 := hp
    have h₁ : rise (fromEnd e p.2.1) < 1 := rise_lt_one hp
    have h₂ : ∀ e', (part w e p).2.1 = level e' ↔ e' = e ∧ p.2.1 = level e' := fun e' =>
      part_eq_level_iff hp
    refine ⟨?_, ?_⟩
    · have h₃ : (e ∈ F → 0 ≤ rise (fromEnd e p.2.1)) := fun he => by
        rw [← rise_zero]
        refine strictMono_rise.monotone ?_
        cases e
        exacts [hp'.1 ⟨rfl, he⟩, sub_nonneg.2 (hp'.2 ⟨rfl, he⟩)]
      cases e
      exacts [⟨h₃, fun _ => h₁.le⟩, ⟨fun _ => sub_nonneg.2 h₁.le, fun he => sub_le_self _ (h₃ he)⟩]
    · simp only [h₂, mem_ofPred]
      exact ⟨fun ⟨e', h, h'⟩ => ⟨e', ⟨h'.1, h⟩, h'.2⟩, fun ⟨e', h, h'⟩ => ⟨e', h.2, h.1, h'⟩⟩

/-- The middle of an arc as a small coupon of width `w`, turned around if `u` is `true`. -/
def plate (w : ℝ) (u : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  if u then subBox (1 / 2 + w / 2) (-w) (31 / 60) (-1 / 30)
  else subBox (1 / 2 - w / 2) w (29 / 60) (1 / 30)

theorem plate_mem {w : ℝ} (hw : 0 < w) (u : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    |(plate w u p).1 - 1 / 2| ≤ w / 2 ∧ (plate w u p).2.1 ∈ Icc (29 / 60 : ℝ) (31 / 60) ∧
      (plate w u p).2.2 = p.2.2 := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩ := hp
  unfold plate
  split_ifs <;> refine ⟨abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> simp only [subBox] <;> nlinarith

theorem mapsTo_plate {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (u : Bool) : MapsTo (plate w u) box box := by
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := plate_mem hw.1 u hp
  obtain ⟨h₁, h₁'⟩ := abs_le.1 h₁
  exact ⟨⟨by linarith [hw.2], by linarith [hw.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩,
    h₃ ▸ hp.2.2⟩

theorem IsThick.comp_plate (hf : IsThick W F f) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (u : Bool) :
    IsThick W ∅ (f ∘ plate w u) := by
  have hm := mapsTo_plate hw u
  have hw' := hw.1
  cases u <;> simp only [plate, if_true, Bool.false_eq_true, if_false] at hm ⊢ <;>
    refine hf.comp_subBox (by nlinarith) hm isOpen_tall box_subset_tall ?_ <;>
    rintro p ⟨hp, -⟩ <;> obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (mem_ofPred.1 hp) <;>
    refine ⟨⟨fun _ => by simp only [subBox]; linarith, fun _ => by simp only [subBox]; linarith⟩,
      iff_of_false ?_ (by simp)⟩ <;> rintro ⟨_ | _, -, h⟩ <;>
    simp only [level_false, level_true] at h <;> linarith

/-- The parts of the arc continue the coupon straight, upside down where it is turned. -/
theorem part_eq_plate (w : ℝ) (u top : Bool) {s t z : ℝ} (ht : |t| < 1 / 2) :
    part w (top != u) (s, level (top == u) + t, z) =
      plate w u (joint 1 0 (top == u) top s t z) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  rw [part_of_ge (by cases u <;> cases top <;> simp [fromEnd, level] <;> linarith)]
  cases u <;> cases top <;>
    simp [fromEnd, level, plate, joint, portPlace, subBox] <;> constructor <;> ring

end FurtherTheory.GraphHQFT
