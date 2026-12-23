/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.PositiveCharts.FaceSign
import Canon.Lemmas.MarkedSurface.Parallel.AxisSide
import Canon.Lemmas.Topology.TriangleDiscSign

/-!
# The side of a crossing and its orientation

A line of the half-plane from one end of an axis to the other has a right and a left side.  A map
of the plane that carries the real axis into the line, in its direction, preserves orientation
exactly when the points above the real axis go to the left.  Far away from the crossing this is no
local question; the line is straightened by a map of the disc that fixes the circle.

## Main statements

* `FurtherNotions.ClosedTwist.exists_straighten`: the straightening.
* `FurtherNotions.ClosedTwist.isOrientationPreservingAt_iff_of_side`: **the orientation of a crossing is
  read on its sides**.
-/

open UpperHalfPlane Topology Filter Set Metric
open Teichmuller
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.ClosedTwist

/-- The open unit interval is a line. -/
theorem exists_unitInterval_chart : ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioo 0 1) ∧
    StrictMonoOn σ (Ioo 0 1) ∧ (∀ y, ∃ t ∈ Ioo (0 : ℝ) 1, σ t = y) ∧
    Tendsto σ (𝓝[>] 0) atBot ∧ Tendsto σ (𝓝[<] 1) atTop := by
  have hpi := Real.pi_pos
  have hmaps : ∀ t ∈ Ioo (0 : ℝ) 1, Real.pi * (t - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hc : Continuous fun t : ℝ => Real.pi * (t - 1 / 2) := by fun_prop
  refine ⟨fun t => Real.tan (Real.pi * (t - 1 / 2)),
    Real.continuousOn_tan_Ioo.comp hc.continuousOn hmaps,
    fun s hs t ht hst => Real.strictMonoOn_tan (hmaps s hs) (hmaps t ht) (by nlinarith),
    fun y => ⟨Real.arctan y / Real.pi + 1 / 2, ⟨?_, ?_⟩, ?_⟩,
    Real.tendsto_tan_neg_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩),
    Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · have := Real.neg_pi_div_two_lt_arctan y
    have : -(1 / 2) < Real.arctan y / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
    linarith
  · have := Real.arctan_lt_pi_div_two y
    have : Real.arctan y / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
    linarith
  · show Real.tan (Real.pi * (Real.arctan y / Real.pi + 1 / 2 - 1 / 2)) = y
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hpi.ne', Real.tan_arctan]
  · have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h using 2
    ring
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hmaps t ht).1
  · have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    convert h using 2
    ring
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using (hmaps t ht).2

variable {m : ℝ → ℍ}

/-- **Straightening a line of the half-plane.**  A line from `0` to `∞` is carried into the real
axis, increasingly, by an injective map of the plane of the disc that preserves orientation and is
affine off the open disc. -/
theorem exists_straighten (hm : Continuous m) (hi : Function.Injective m)
    (hbot : Tendsto (fun s => horoCayley (m s)) atBot (𝓝 (-1)))
    (htop : Tendsto (fun s => horoCayley (m s)) atTop (𝓝 1)) :
    ∃ k : ℂ → ℂ, Continuous k ∧ Function.Injective k ∧ (∀ z, Complex.localSign k z = 1) ∧
      (∀ z, 1 ≤ ‖z‖ → k z = (z + 1) / 2) ∧
      (∀ z : ℍ, (k (horoCayley z)).im = 0 ↔ z ∈ range m) ∧
      StrictMono fun s => (k (horoCayley (m s))).re := by
  obtain ⟨σ, hσc, hσm, hσs, hσ0, hσ1⟩ := exists_unitInterval_chart
  obtain ⟨k, hk, hki, hk1, hkout, hkD, hkm⟩ := Complex.exists_straighten_of_crosscut
    (a := fun w => horoCayley (m (σ w.re))) (D := {w | w.im = 0 ∧ w.re ∈ Ioo (0 : ℝ) 1})
    (fun t h0 h1 => ⟨Complex.ofReal_im t, h0, h1⟩)
    (continuous_horoCayley.comp_continuousOn (hm.comp_continuousOn
      (hσc.comp Complex.continuous_re.continuousOn fun w hw => hw.2)))
    (fun w hw z hz h => Complex.ext (hσm.injOn hw.2 hz.2 (hi (injective_horoCayley h)))
      (hw.1.trans hz.1.symm))
    (fun w _ => norm_horoCayley_lt_one _) (ζ₀ := -1) (ζ₁ := 1) (by simp) (by simp) (by norm_num)
    (by simpa [Function.comp_def] using hbot.comp hσ0)
    (by simpa [Function.comp_def] using htop.comp hσ1)
  have hout : ∀ z, 1 ≤ ‖z‖ → k z = (z + 1) / 2 := fun z hz => by
    rw [hkout z hz]
    norm_num
  have hreal : ∀ s, (k (horoCayley (m s))).im = 0 := fun s => by
    obtain ⟨t, ht, rfl⟩ := hσs s
    exact (hkD (t : ℂ) ⟨Complex.ofReal_im t, ht⟩).2 ⟨t, ht.1, ht.2, rfl⟩
  have hcont : Continuous fun s => (k (horoCayley (m s))).re :=
    Complex.continuous_re.comp (hk.comp (continuous_horoCayley.comp hm))
  refine ⟨k, hk, hki, hk1, hout, fun z => ⟨fun hz => ?_, ?_⟩, fun s s' hs => ?_⟩
  · set x := (k (horoCayley z)).re with hx
    have hzx : k (horoCayley z) = x := Complex.ext (by simp [hx]) (by simp [hz])
    have hlt := norm_horoCayley_lt_one z
    have hbd : |2 * x - 1| < 1 := by
      by_contra hle
      have hn : 1 ≤ ‖((2 * x - 1 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]
        exact not_lt.1 hle
      have e : k ((2 * x - 1 : ℝ) : ℂ) = x := by
        rw [hout _ hn]
        push_cast
        ring
      rw [hki (hzx.trans e.symm)] at hlt
      exact absurd hlt (not_lt.2 hn)
    obtain ⟨h0, h1⟩ := abs_lt.1 hbd
    have hl : Tendsto (fun s => (k (horoCayley (m s))).re) atBot (𝓝 0) := by
      have := ((Complex.continuous_re.comp hk).tendsto (-1)).comp hbot
      simpa [Function.comp_def, hout (-1) (by simp)] using this
    have hr : Tendsto (fun s => (k (horoCayley (m s))).re) atTop (𝓝 1) := by
      have := ((Complex.continuous_re.comp hk).tendsto 1).comp htop
      simpa [Function.comp_def, hout 1 (by simp)] using this
    obtain ⟨a, ha⟩ := (hl.eventually_lt_const (show (0 : ℝ) < x by linarith)).exists
    obtain ⟨b, hb⟩ := (hr.eventually_const_lt (show x < 1 by linarith)).exists
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha.le⟩ ⟨b, hb.le⟩
    exact ⟨s, injective_horoCayley (hki (Complex.ext hs ((hreal s).trans hz.symm)))⟩
  · rintro ⟨s, rfl⟩
    exact hreal s
  · obtain ⟨t, ht, rfl⟩ := hσs s
    obtain ⟨t', ht', rfl⟩ := hσs s'
    simpa using hkm t t' ht.1 ((hσm.lt_iff_lt ht ht').1 hs) ht'.2

variable {k : ℂ → ℂ}

/-- The straightened line has its right side below and its left side above. -/
theorem mul_im_neg_of_side (hk : Continuous k) (hout : ∀ z, 1 ≤ ‖z‖ → k z = (z + 1) / 2)
    (haxis : ∀ z : ℍ, (k (horoCayley z)).im = 0 ↔ z ∈ range m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {V : Set ℍ} (hV : IsPreconnected V) (hd : Disjoint V (range m)) {r : ℝ}
    (hr : ∀ z : ℍ, r * z.im < ε * z.re → z ∈ V) {z : ℍ} (hz : z ∈ V) :
    ε * (k (horoCayley z)).im < 0 := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- a point far out on the side
  let w : ℝ → ℂ := fun t => ((ε + t * Complex.I) - Complex.I) / ((ε + t * Complex.I) + Complex.I)
  have hw0 : w 0 = -(ε * Complex.I) := by
    have hne : (ε : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have e : (ε : ℂ) * ε = 1 := by exact_mod_cast hε2
    simp only [w, Complex.ofReal_zero, zero_mul, add_zero]
    rw [div_eq_iff hne]
    linear_combination Complex.I * e + ε * Complex.I_mul_I
  have hwc : ContinuousAt w 0 := by
    have hne : ((ε : ℂ) + (0 : ℝ) * Complex.I) + Complex.I ≠ 0 := fun h => by
      simpa using congrArg Complex.im h
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hne
  have hneg : ε * (k (w 0)).im < 0 := by
    rw [hw0, hout _ (by rcases hε with rfl | rfl <;> simp)]
    rcases hε with rfl | rfl <;> norm_num
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ε * (k (w t)).im < 0 ∧ r * t < 1 ∧ 0 < t := by
    have h1 : ContinuousAt (fun t => ε * (k (w t)).im) 0 :=
      continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (hk.continuousAt.comp hwc))
    have h2 : ContinuousAt (fun t : ℝ => r * t) 0 := by fun_prop
    exact ((h1.eventually_lt_const hneg).filter_mono nhdsWithin_le_nhds).and
      (((h2.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)
  obtain ⟨t, h1, h2, ht⟩ := hev.exists
  let y : ℍ := UpperHalfPlane.mk ⟨ε, t⟩ ht
  have hy : y ∈ V := hr y (h2.trans_eq hε2.symm)
  have hyw : horoCayley y = w t := by
    have e : (y : ℂ) = ε + t * Complex.I := Complex.ext (by simp [y]) (by simp [y])
    rw [horoCayley, e]
  have hcont : ContinuousOn (fun z => ε * (k (horoCayley z)).im) V :=
    (continuous_const.mul (Complex.continuous_im.comp (hk.comp continuous_horoCayley))).continuousOn
  by_contra hle
  obtain ⟨x, hx, hx0⟩ := hV.intermediate_value hy hz hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hyw]; exact h1.le, not_lt.1 hle⟩)
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε2
  exact disjoint_left.1 hd hx ((haxis x).1 ((mul_eq_zero.1 hx0).resolve_left hε0))

/-- **The orientation of a crossing is read on its sides.**  Let `u` be an injective continuous map
of the plane into the half-plane that carries the real axis, and no other point, into a line `l`
from one end of an axis to the other, in the direction of `l`.  It preserves orientation exactly
when the points above the real axis go to the left of `l`. -/
theorem isOrientationPreservingAt_iff_of_side {g : SL(2, ℝ)} {l : ℝ → ℍ} (hl : Continuous l)
    (hli : Function.Injective l) (hbot : Tendsto (fun s => horoCayley (g⁻¹ • l s)) atBot (𝓝 (-1)))
    (htop : Tendsto (fun s => horoCayley (g⁻¹ • l s)) atTop (𝓝 1)) {u : ℂ → ℍ} (hu : Continuous u)
    (hui : Function.Injective u) {θ : ℝ → ℝ} (hθ : StrictMono θ) (huθ : ∀ x : ℝ, u x = l (θ x))
    (hul : ∀ z, u z ∈ range l → z.im = 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {V : Set ℍ}
    (hV : IsPreconnected V) (hd : Disjoint V (range l)) {r : ℝ}
    (hr : ∀ z : ℍ, r * (g⁻¹ • z).im < ε * (g⁻¹ • z).re → z ∈ V) (huV : ∀ z, 0 < z.im → u z ∈ V) :
    IsOrientationPreservingAt (fun z => (u z : ℂ)) 0 ↔ ε = -1 := by
  have hgc : Continuous fun z : ℍ => g⁻¹ • z := continuous_const_smul _
  obtain ⟨k, hk, hki, hk1, hout, haxis, hmono⟩ := exists_straighten (hgc.comp hl)
    ((MulAction.injective g⁻¹).comp hli) hbot htop
  have hax : ∀ z, (k (horoCayley (g⁻¹ • z))).im = 0 ↔ z ∈ range l := fun z => by
    rw [haxis, range_comp]
    exact (MulAction.injective g⁻¹).mem_set_image
  -- the map in the straightened coordinate
  let D : ℂ → ℂ := fun w => horoCayley (g⁻¹ • ofComplex w)
  have hDc : ContinuousOn D {w | 0 < w.im} := fun w hw =>
    (FurtherTheory.isOrientationPreservingAt_horoCayley_smul g⁻¹ ⟨w, hw⟩).1.continuousWithinAt
  have hDi : InjOn D {w | 0 < w.im} := fun w hw w' hw' h => by
    have h' := MulAction.injective g⁻¹ (injective_horoCayley h)
    rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw'] at h'
    exact congrArg UpperHalfPlane.coe h'
  have hDu : ∀ z, D (u z) = horoCayley (g⁻¹ • u z) := fun z => by simp only [D, ofComplex_apply]
  have hD1 : Complex.localSign D (u 0) = 1 :=
    if_pos (FurtherTheory.isOrientationPreservingAt_horoCayley_smul g⁻¹ (u 0))
  have huc : Continuous fun z => (u z : ℂ) := continuous_coe.comp hu
  have hui' : Function.Injective fun z => (u z : ℂ) := fun z w h => hui (UpperHalfPlane.ext h)
  have hF : Continuous fun z => k (horoCayley (g⁻¹ • u z)) :=
    hk.comp (continuous_horoCayley.comp (hgc.comp hu))
  have hFi : Function.Injective fun z => k (horoCayley (g⁻¹ • u z)) := fun z w h =>
    hui (MulAction.injective g⁻¹ (injective_horoCayley (hki h)))
  have hsign : Complex.localSign (fun z => k (horoCayley (g⁻¹ • u z))) 0 =
      Complex.localSign (fun z => (u z : ℂ)) 0 := by
    have e : (fun z => k (horoCayley (g⁻¹ • u z))) = k ∘ D ∘ fun z => (u z : ℂ) :=
      funext fun z => by simp only [Function.comp_apply, hDu]
    have hDuc : Continuous (D ∘ fun z => (u z : ℂ)) := by
      rw [show (D ∘ fun z => (u z : ℂ)) = fun z => horoCayley (g⁻¹ • u z) from funext hDu]
      exact continuous_horoCayley.comp (hgc.comp hu)
    have hDui : Function.Injective (D ∘ fun z => (u z : ℂ)) := fun z w h =>
      hui' (hDi (u z).im_pos (u w).im_pos h)
    rw [e, Complex.localSign_comp isOpen_univ hDuc.continuousOn hDui.injOn isOpen_univ
      hk.continuousOn hki.injOn (mem_univ _) (mem_univ _), hk1, one_mul,
      Complex.localSign_comp isOpen_univ huc.continuousOn hui'.injOn isOpen_upperHalfPlaneSet hDc
        hDi (mem_univ _) (u 0).im_pos, hD1, one_mul]
  have hone : IsOrientationPreservingAt (fun z => (u z : ℂ)) 0 ↔
      Complex.localSign (fun z => (u z : ℂ)) 0 = 1 := by
    unfold Complex.localSign
    split_ifs with h
    · simp [h]
    · simp only [h, false_iff]
      norm_num
  have hside : ∀ z, 0 < z.im → ε * (k (horoCayley (g⁻¹ • u z))).im < 0 := fun z hz =>
    mul_im_neg_of_side (m := fun s => g⁻¹ • l s) (V := (fun z => g⁻¹ • z) '' V) (r := r) hk hout
      haxis hε (hV.image _ hgc.continuousOn) (by
        rw [show (range fun s => g⁻¹ • l s) = (fun z => g⁻¹ • z) '' range l from range_comp _ _]
        exact (disjoint_image_iff (MulAction.injective g⁻¹)).2 hd)
      (fun w hw => ⟨g • w, hr _ (by rwa [inv_smul_smul]), inv_smul_smul _ _⟩)
      (mem_image_of_mem _ (huV z hz))
  rw [hone, ← hsign, MarkedSurface.localSign_eq_one_iff_of_axis isOpen_univ hF.continuousOn
    hFi.injOn (mem_univ _) Complex.zero_im (fun z _ => ?_) fun z _ w _ hz hw hzw => ?_]
  · constructor
    · rintro ⟨ρ, hρ, h⟩
      refine hε.resolve_left ?_
      rintro rfl
      have hz : 0 < ((ρ / 2 : ℝ) * Complex.I : ℂ).im := by simpa using hρ
      have h1 := h ((ρ / 2 : ℝ) * Complex.I) (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith) (mem_univ _) hz
      have h2 := hside _ hz
      linarith
    · rintro rfl
      exact ⟨1, one_pos, fun z _ _ hz => by linarith [hside z hz]⟩
  · rw [hax]
    refine ⟨hul z, fun hz => ?_⟩
    rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [hz]), huθ]
    exact mem_range_self _
  · rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [hz]),
      show w = (w.re : ℂ) from Complex.ext (by simp) (by simp [hw])]
    simp only [huθ]
    exact hmono (hθ hzw)

end FurtherNotions.ClosedTwist
