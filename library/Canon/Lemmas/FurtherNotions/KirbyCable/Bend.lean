/-
A box bent over, in which parallel lines are nested arches.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.LatticeConjectures.Skein.Loop.BendMaps
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherNotions.KirbyCable.Arch
import Canon.Lemmas.RibbonGraph.HeightProfiles

/-!
# The bent box

A long box with two coupons, an upright one near its bottom and one that is turned by half a turn
near its top, is bent over, so that both coupons stand upright in the lower half of the cube, side
by side. The straight lines between them then run through nested arches in the upper half.

The planar map behind it is the inverse of four shears. The time along the long box and the number
of an arch give a place under the arch and a height over it: the time is slanted against the side,
the height is measured from a concave arch, the place is slanted back, so that both legs of an arch
are vertical, and places and heights are stretched. So the arches are explicit curves, and the box
is smooth by the inverse function theorem.

* `FurtherNotions.KirbyCable.IsBend`: the properties of a bent box.
* `FurtherNotions.KirbyCable.exists_isBend`: every long box can be bent.
* `FurtherNotions.KirbyCable.isArch_archPoint`: the lines of the box are arches.
* `FurtherNotions.KirbyCable.exists_inverse_of_isPositiveMap`: the inverse of a bijective positive map.
-/

open Set Filter RibbonGraphB LatticeConjectures.Skein
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

/-! ### Positive maps -/

/-- A shear of the last coordinate that increases with it is a positive map. -/
theorem isPositiveMap_shearTop {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (hpos : ∀ y h, 0 < deriv (g y) h) :
    IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, g p.2.1 p.2.2)) univ where
  contDiffOn := (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (hg.comp contDiff_snd))).contDiffOn
  injOn p _ q _ h := by
    obtain ⟨d, y, z⟩ := p
    obtain ⟨d', y', z'⟩ := q
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    obtain rfl := (strictMono_of_deriv_pos fun z => hpos y z).injective h
    rfl
  det_pos p _ := by
    have hd := (hg.differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, g p.2.1 p.2.2)) _ p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst.prodMk hd)
    have e : deriv (g p.2.1) p.2.2 = fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p.2 (0, 1) :=
      (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => g q.1 q.2) p.2.2
        ((hg.differentiable (by simp) p.2).hasFDerivAt : HasFDerivAt _ _ (p.2.1, p.2.2))
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2))).deriv
    have := hpos p.2.1 p.2.2
    simpa [hf.fderiv, det3, ← e] using this

/-- The inverse of a bijective positive map is a positive map. -/
theorem exists_inverse_of_isPositiveMap {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : IsPositiveMap f univ)
    (hs : Function.Surjective f) :
    ∃ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsPositiveMap g univ ∧ (∀ p, g (f p) = p) ∧ ∀ p, f (g p) = p := by
  obtain ⟨-, hg⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hf.contDiffOn
    hf.injOn fun p hp => by
      have h := injective_of_det3_pos _ (hf.det_pos p hp)
      exact ⟨h, LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) h⟩
  rw [image_univ, hs.range_eq] at hg
  have hl : ∀ p, Function.invFunOn f univ (f p) = p := fun p =>
    hf.injOn.leftInvOn_invFunOn (mem_univ p)
  have hr : ∀ p, f (Function.invFunOn f univ p) = p := fun p => by
    obtain ⟨q, rfl⟩ := hs p
    rw [hl]
  refine ⟨_, ⟨hg, fun p _ q _ h => by rw [← hr p, h, hr q], fun p _ => ?_⟩, hl, hr⟩
  obtain ⟨q, rfl⟩ := hs p
  have h1 := ((contDiffOn_univ.1 hg).differentiable (by simp) (f q)).hasFDerivAt.comp q
    ((contDiffOn_univ.1 hf.contDiffOn).differentiable (by simp) q).hasFDerivAt
  have h2 : fderiv ℝ (Function.invFunOn f univ) (f q) ∘L fderiv ℝ f q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    refine h1.unique ?_
    rw [show Function.invFunOn f univ ∘ f = id from funext hl]
    exact hasFDerivAt_id q
  have h3 := det3_map (fderiv ℝ (Function.invFunOn f univ) (f q)) (fderiv ℝ f q (1, 0, 0))
    (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))
  simp only [← ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.id_apply] at h3
  have h4 : det3 ((1, 0, 0) : ℝ × ℝ × ℝ) (0, 1, 0) (0, 0, 1) = 1 := by simp [det3]
  rw [h4] at h3
  exact (mul_pos_iff_of_pos_right (hf.det_pos q (mem_univ _))).1 (h3 ▸ one_pos)

/-! ### The functions of the shears -/

/-- The side is odd about the middle. -/
theorem bendSide_one_sub (y : ℝ) : bendSide (1 - y) = -bendSide y := by
  rw [bendSide, bendSide, show 3 * (1 - y) - 1 = 1 - (3 * y - 1) by ring,
    Real.smoothTransition_one_sub]
  ring

/-- The side vanishes in the middle. -/
theorem bendSide_half : bendSide (1 / 2) = 0 := by
  have := bendSide_one_sub (1 / 2)
  norm_num at this ⊢
  linarith

/-- The arch is symmetric about the middle. -/
theorem bendArch_one_sub (t : ℝ) : bendArch (1 - t) = bendArch t := by
  rw [bendArch, bendArch, show 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) by ring,
    Real.smoothTransition_one_sub]
  ring

/-- The arch lies above the lower one of its two legs' lines. -/
theorem min_le_bendArch (t : ℝ) : min (t - 1 / 6) (5 / 6 - t) ≤ bendArch t := by
  have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
  rw [bendArch]
  rcases le_total t (1 / 2) with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- A place, moved towards the left on the left side and towards the right on the right side in
proportion to a height. -/
def slant (ε t u : ℝ) : ℝ :=
  t - bendSide t * saturate ε u

/-- The slant is smooth. -/
theorem contDiff_slant (ε : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => slant ε q.1 q.2 :=
  contDiff_fst.sub ((contDiff_bendSide.comp contDiff_fst).mul (contDiff_saturate.comp contDiff_snd))

/-- The slant is symmetric about the middle. -/
theorem slant_one_sub (ε t u : ℝ) : slant ε (1 - t) u = 1 - slant ε t u := by
  rw [slant, slant, bendSide_one_sub]
  ring

/-- The slant fixes the middle. -/
theorem slant_half (ε u : ℝ) : slant ε (1 / 2) u = 1 / 2 := by
  have := slant_one_sub ε (1 / 2) u
  norm_num at this ⊢
  linarith

/-- The derivative of the slant along a curve. -/
theorem hasDerivAt_slant {ε t' u' x : ℝ} {t u : ℝ → ℝ} (ht : HasDerivAt t t' x)
    (hu : HasDerivAt u u' x) : HasDerivAt (fun x => slant ε (t x) (u x))
      (t' - (deriv bendSide (t x) * t' * saturate ε (u x) +
        bendSide (t x) * (saturateSlope ε (u x) * u'))) x :=
  ht.sub (((contDiff_bendSide.differentiable (by simp) _).hasDerivAt.comp x ht).mul
    ((hasDerivAt_saturate _).comp x hu))

section Slant

variable {ε : ℝ} (hε : 0 < ε)

include hε

/-- The slant moves a place by at most twice the width. -/
theorem abs_slant_sub_le (t u : ℝ) : |slant ε t u - t| ≤ 2 * ε := by
  rw [slant, sub_sub_cancel_left, abs_neg, abs_mul]
  calc |bendSide t| * |saturate ε u| ≤ 1 * (2 * ε) :=
        mul_le_mul (abs_bendSide_le t) (abs_saturate_le hε _) (abs_nonneg _) zero_le_one
    _ = 2 * ε := one_mul _

/-- The slant is onto in the place. -/
theorem exists_slant_eq (s u : ℝ) : ∃ t, slant ε t u = s := by
  have hc : Continuous fun t => slant ε t u :=
    (contDiff_slant ε).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show s - 2 * ε ≤ s + 2 * ε by linarith)
    hc.continuousOn (show s ∈ Icc _ _ from
      ⟨by linarith [(abs_le.1 (abs_slant_sub_le hε (s - 2 * ε) u)).2],
        by linarith [(abs_le.1 (abs_slant_sub_le hε (s + 2 * ε) u)).1]⟩)
  exact ⟨t, ht⟩

variable (hs : ∀ y, |deriv bendSide y| * (2 * ε) < 1)

include hs

/-- The slope of the slant. -/
theorem slant_slope_pos (t u : ℝ) : 0 < 1 - deriv bendSide t * saturate ε u := by
  have h : |deriv bendSide t * saturate ε u| ≤ |deriv bendSide t| * (2 * ε) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_saturate_le hε u) (abs_nonneg _)
  linarith [le_abs_self (deriv bendSide t * saturate ε u), hs t]

/-- The slant increases with the place. -/
theorem deriv_slant_pos (t u : ℝ) : 0 < deriv (fun t => slant ε t u) t := by
  rw [(hasDerivAt_slant (hasDerivAt_id' t) (hasDerivAt_const t u)).deriv]
  have := slant_slope_pos hε hs t u
  linarith

/-- The slant is strictly increasing in the place. -/
theorem strictMono_slant (u : ℝ) : StrictMono fun t => slant ε t u :=
  strictMono_of_deriv_pos fun t => deriv_slant_pos hε hs t u

end Slant

/-! ### The arches -/

/-- The height at the time `t` over the arch `u`. -/
def archHeight (ε t u : ℝ) : ℝ :=
  u + bendArch (slant ε t u)

/-- The place at the time `t` under the arch `u`. -/
def archPlace (ε t u : ℝ) : ℝ :=
  slant ε (slant ε t u) (archHeight ε t u)

/-- The heights of the arches are smooth. -/
theorem contDiff_archHeight (ε : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => archHeight ε q.1 q.2 :=
  contDiff_snd.add (contDiff_bendArch.comp (contDiff_slant ε))

/-- The places under the arches are smooth. -/
theorem contDiff_archPlace (ε : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => archPlace ε q.1 q.2 :=
  (contDiff_slant ε).comp ((contDiff_slant ε).prodMk (contDiff_archHeight ε))

/-- The arches are symmetric about the middle. -/
theorem archHeight_one_sub (ε t u : ℝ) : archHeight ε (1 - t) u = archHeight ε t u := by
  rw [archHeight, archHeight, slant_one_sub, bendArch_one_sub]

/-- The arches are symmetric about the middle. -/
theorem archPlace_one_sub (ε t u : ℝ) : archPlace ε (1 - t) u = 1 - archPlace ε t u := by
  rw [archPlace, archPlace, archHeight_one_sub, slant_one_sub, slant_one_sub]

section Arches

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 48)

include hε hε'

/-- The left legs of the arches are straight. -/
theorem archHeight_left {t u : ℝ} (ht : |t - 1 / 6| ≤ ε) (hu : |u| ≤ ε) :
    archHeight ε t u = t - 1 / 6 := by
  have := abs_le.1 ht
  have := abs_le.1 hu
  rw [archHeight, slant, bendSide_of_le (by linarith), saturate_of_abs_le hε hu,
    bendArch_of_le (by linarith)]
  ring

/-- The left legs of the arches are vertical. -/
theorem archPlace_left {t u : ℝ} (ht : |t - 1 / 6| ≤ ε) (hu : |u| ≤ ε) :
    archPlace ε t u = 1 / 6 - u := by
  have := abs_le.1 ht
  have := abs_le.1 hu
  rw [archPlace, archHeight_left hε hε' ht hu]
  rw [slant, slant, bendSide_of_le (show t ≤ 1 / 3 by linarith), saturate_of_abs_le hε hu,
    bendSide_of_le (by linarith), saturate_of_abs_le hε ht]
  ring

/-- A point over the row is not before the beginning of its arch. -/
theorem le_of_archPlace {t u : ℝ} (h0 : 0 ≤ archHeight ε t u)
    (h1 : 1 / 6 - ε ≤ archPlace ε t u) : 1 / 6 ≤ t := by
  by_contra hcon
  have ht := not_le.1 hcon
  have hsat := abs_le.1 (abs_saturate_le hε u)
  have e1 : slant ε t u = t - saturate ε u := by
    rw [slant, bendSide_of_le (by linarith), one_mul]
  have hq : slant ε t u ≤ 1 / 4 := by linarith
  have e2 : archHeight ε t u = u + (t - saturate ε u - 1 / 6) := by
    rw [archHeight, bendArch_of_le hq, e1]
  have hlt : saturate ε u < u := by linarith
  have hu : ε < u := by
    by_contra hcon'
    rcases le_or_gt 0 u with h | h
    · exact hlt.ne (saturate_of_abs_le hε (abs_le.2 ⟨by linarith, not_lt.1 hcon'⟩))
    · exact hlt.not_ge (le_saturate_of_nonpos h.le)
  have hsat' : ε ≤ saturate ε u := by
    have := monotone_saturate (ε := ε) hu.le
    rwa [saturate_of_abs_le hε (abs_of_pos hε).le] at this
  have hnn : 0 ≤ saturate ε (archHeight ε t u) := by
    have := monotone_saturate (ε := ε) h0
    rwa [saturate_of_abs_le hε (by rw [abs_zero]; exact hε.le)] at this
  have e3 : archPlace ε t u = slant ε t u - saturate ε (archHeight ε t u) := by
    rw [archPlace, slant, bendSide_of_le (by linarith), one_mul]
  linarith

/-- A point over the row is not after the end of its arch. -/
theorem mem_of_archPlace {t u : ℝ} (h0 : 0 ≤ archHeight ε t u)
    (h1 : archPlace ε t u ∈ Icc (1 / 6 - ε) (5 / 6 + ε)) : t ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
  refine ⟨le_of_archPlace hε hε' h0 h1.1, ?_⟩
  have := le_of_archPlace hε hε' (t := 1 - t) (u := u) (by rwa [archHeight_one_sub])
    (by rw [archPlace_one_sub]; linarith [h1.2])
  linarith

/-- Between its legs an arch is higher, and it stays over the row. -/
theorem mem_of_arch (hs : ∀ y, |deriv bendSide y| * (2 * ε) < 1) {t u : ℝ}
    (ht : t ∈ Ioc (1 / 6 + ε / 2) (1 / 2)) (hu : u ∈ Ico (-ε) ε) :
    ε / 2 < archHeight ε t u ∧ archPlace ε t u ∈ Ioc (1 / 6 - ε) (1 / 2) := by
  have hm : StrictMonoOn bendArch (Iic (1 / 2)) := strictMonoOn_of_deriv_pos (convex_Iic _)
    contDiff_bendArch.continuous.continuousOn fun x hx => deriv_bendArch_pos (by simpa using hx)
  have hu' : |u| ≤ ε := abs_le.2 ⟨hu.1, hu.2.le⟩
  have hsl : slant ε t u ≤ 1 / 2 :=
    ((strictMono_slant hε hs u).monotone ht.2).trans_eq (slant_half ε u)
  have h1 : ε / 2 < archHeight ε t u := by
    have h0 := archHeight_left hε hε' (t := 1 / 6 + ε / 2) (u := u)
      (abs_le.2 ⟨by linarith, by linarith⟩) hu'
    have h2 := hm (((strictMono_slant hε hs u) ht.1).le.trans hsl) hsl
      ((strictMono_slant hε hs u) ht.1)
    simp only [archHeight] at h0 h2 ⊢
    linarith
  refine ⟨h1, ?_, ?_⟩
  · rcases le_or_gt (slant ε t u) (1 / 4) with h | h
    · have h2 := saturate_le_of_nonneg (ε := ε) (half_pos hε |>.trans h1).le
      have h3 : archHeight ε t u = u + (slant ε t u - 1 / 6) := by
        rw [archHeight, bendArch_of_le h]
      have h4 : archPlace ε t u = slant ε t u - saturate ε (archHeight ε t u) := by
        rw [archPlace, slant, bendSide_of_le (by linarith), one_mul]
      linarith [hu.2]
    · have := (abs_le.1 (abs_slant_sub_le hε (slant ε t u) (archHeight ε t u))).1
      rw [archPlace]
      linarith
  · exact ((strictMono_slant hε hs _).monotone hsl).trans_eq (slant_half ε _)

end Arches

/-! ### The profiles -/

/-- The places in the row: the legs become wide, and the middle stays in place. -/
theorem exists_rowProfile {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 48) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ s, 0 < deriv R s) ∧ Function.Surjective R ∧
      (∀ s, R (1 - s) = 1 - R s) ∧
      ∀ s ≤ 1 / 6 + ε, R s = 3 / (16 * ε) * (s - (1 / 6 - ε)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 3 / (16 * ε) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haε : a * ε = 3 / 16 := by rw [ha]; field_simp
  obtain ⟨φ, h1, h2, h3, h4⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 1 / 6 + ε) (b := 5 / 6 - ε) (α₀ := a) (β₀ := -(a * (1 / 6 - ε))) (α₁ := a)
    (β₁ := 1 - a + a * (1 / 6 - ε)) (by linarith) ha0 ha0 (by nlinarith)
  have hφ := h1.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => (φ s + 1 - φ (1 - s)) / 2)
      ((deriv φ s + deriv φ (1 - s)) / 2) s := fun s => by
    have := (((hφ s).hasDerivAt.add_const 1).sub ((hφ (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_sub 1))).div_const 2
    exact this.congr_deriv (by ring)
  have hl : ∀ s ≤ 1 / 6 + ε, (φ s + 1 - φ (1 - s)) / 2 = a * s + -(a * (1 / 6 - ε)) :=
    fun s hs => by
      rw [h3 s hs, h4 (1 - s) (by linarith)]
      ring
  have hr : ∀ s, 5 / 6 - ε ≤ s →
      (φ s + 1 - φ (1 - s)) / 2 = a * s + (1 - a + a * (1 / 6 - ε)) := fun s hs => by
    rw [h4 s hs, h3 (1 - s) (by linarith)]
    ring
  have hc : ContDiff ℝ ∞ fun s => (φ s + 1 - φ (1 - s)) / 2 :=
    ((h1.add contDiff_const).sub (h1.comp (contDiff_const.sub contDiff_id))).div_const 2
  refine ⟨fun s => (φ s + 1 - φ (1 - s)) / 2, hc, fun s => ?_, hc.continuous.surjective
    (SmoothReparam.tendsto_atTop_of_eq_affine ha0 hr)
    (SmoothReparam.tendsto_atBot_of_eq_affine ha0 hl), fun s => ?_, fun s hs => ?_⟩
  · rw [(hd s).deriv]
    linarith [h2 s, h2 (1 - s)]
  · simp only [sub_sub_cancel]
    ring
  · simp only [hl s hs, ← ha]
    ring

/-- The heights in the box: low heights are stretched, and the arches stay below the top. -/
theorem exists_levelProfile {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℝ → ℝ, ContDiff ℝ ∞ Z ∧ (∀ h, 0 < deriv Z h) ∧ Function.Surjective Z ∧
      (∀ h ≤ 5 / 8 * ε, Z h = h / ε) ∧ ∀ h, ε ≤ h → Z h = 3 / 4 + (h - ε) / 2 := by
  have hi : 0 < ε⁻¹ := inv_pos.2 hε
  have hl : ε⁻¹ * (5 / 8 * ε) = 5 / 8 := by field_simp
  obtain ⟨φ, h1, h2, h3, h4⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 5 / 8 * ε) (b := ε) (α₀ := ε⁻¹) (β₀ := 0) (α₁ := 1 / 2) (β₁ := 3 / 4 - ε / 2)
    (by linarith) hi (by norm_num) (by rw [hl]; linarith)
  exact ⟨φ, h1, h2, h1.continuous.surjective
    (SmoothReparam.tendsto_atTop_of_eq_affine (by norm_num) h4)
    (SmoothReparam.tendsto_atBot_of_eq_affine hi h3), fun h hh => by
      rw [h3 h hh, add_zero, div_eq_inv_mul], fun h hh => by rw [h4 h hh]; ring⟩

/-- An increasing function after an increasing affine map. -/
theorem comp_affine_profile {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hd : ∀ z, 0 < deriv h z) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ ∞ (fun t => h (a * t + b)) ∧ ∀ t, 0 < deriv (fun t => h (a * t + b)) t := by
  refine ⟨hc.comp ((contDiff_const.mul contDiff_id).add contDiff_const), fun t => ?_⟩
  have := (hc.differentiable (by simp) (a * t + b)).hasDerivAt.comp t (hasDerivAt_affine a b t)
  rw [show deriv (fun t => h (a * t + b)) t = _ from this.deriv]
  exact mul_pos (hd _) ha

/-- The places across the long box: a short interval becomes the strip. -/
theorem exists_acrossProfile {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 48) {x : ℝ × ℝ}
    (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ c, 0 < deriv A c) ∧
      (∀ c ∈ Icc (-1 : ℝ) 1, A c ∈ Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8),
        A (16 / 3 * ε * y - ε) = x.1 + (4 * y - 1 / 2) * (x.2 - x.1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 3 / 2 * (x.2 - x.1) / ε := ⟨_, rfl⟩
  have hx' : 0 < x.2 - x.1 := sub_pos.2 hx.2.1
  have ha0 : 0 < a := by rw [ha]; positivity
  have haε : a * ε = 3 / 2 * (x.2 - x.1) := by rw [ha]; field_simp
  obtain ⟨h, h1, h2, -, -, h3, h4, -, h5, h6⟩ := exists_height_profile (a := a)
    (b := x.1 - (x.2 - x.1) / 2 - a * (1 - ε) / 2) (p := (1 - ε / 3) / 2) (q := (1 + ε) / 2) ha0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨h7, h8⟩ := comp_affine_profile h1 h2 one_half_pos (1 / 2)
  refine ⟨_, h7, h8, fun c hc => ⟨h5.ge.trans (h4.monotone (by linarith [hc.1])),
    (h4.monotone (by linarith [hc.2])).trans h6.le⟩, fun y hy => ?_⟩
  · have hy1 := mul_le_mul_of_nonneg_left hy.1 hε.le
    have hy2 := mul_le_mul_of_nonneg_left hy.2 hε.le
    rw [(h3 _ ⟨by linarith, by linarith⟩).1]
    linear_combination (8 / 3 * y) * haε

/-- The places along the long box: two short intervals become the heights of the coupons. -/
theorem exists_alongProfile {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 48) {l r : ℝ × ℝ}
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∀ t, 0 < deriv L t) ∧ L (1 / 6) = 0 ∧ L (5 / 6) = 1 ∧
      (∀ z ∈ Icc (0 : ℝ) 1, L (1 / 6 + ε * ((1 + z) / 6)) = l.1 + z * (l.2 - l.1)) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, L (5 / 6 - ε * ((1 + z) / 6)) = r.2 - z * (r.2 - r.1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 * (l.2 - l.1) / ε := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * (r.2 - r.1) / ε := ⟨_, rfl⟩
  have hl' : 0 < l.2 - l.1 := sub_pos.2 hl.2
  have hr' : 0 < r.2 - r.1 := sub_pos.2 hr.1
  have ha0 : 0 < a := by rw [ha]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  have haε : a * ε = 4 * (l.2 - l.1) := by rw [ha]; field_simp
  have hcε : c * ε = 4 * (r.2 - r.1) := by rw [hc]; field_simp
  obtain ⟨h, h1, h2, -, -, h3, -, h4, -, -, h5, h6⟩ := exists_height_profile₃ (a₁ := a)
    (b₁ := l.1 - (l.2 - l.1)) (p₁ := ε / 4) (q₁ := ε / 2) (a₂ := r.1 - l.2) (b₂ := l.2)
    (p₂ := 1 / 3) (q₂ := 2 / 3) (a₃ := c) (b₃ := r.2 + (r.2 - r.1) - c) (p₃ := 1 - ε / 2)
    (q₃ := 1 - ε / 4) ha0 (by linarith) hc0 (by linarith) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨h7, h8⟩ := comp_affine_profile h1 h2 (show (0 : ℝ) < 3 / 2 by norm_num) (-(1 / 4))
  refine ⟨_, h7, h8, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · norm_num [h5]
  · norm_num [h6]
  · have hz1 := mul_le_mul_of_nonneg_left hz.1 hε.le
    have hz2 := mul_le_mul_of_nonneg_left hz.2 hε.le
    rw [(h3 _ ⟨by linarith, by linarith⟩).1]
    linear_combination ((1 + z) / 4) * haε
  · have hz1 := mul_le_mul_of_nonneg_left hz.1 hε.le
    have hz2 := mul_le_mul_of_nonneg_left hz.2 hε.le
    rw [(h4 _ ⟨by linarith, by linarith⟩).1]
    linear_combination (-(1 + z) / 4) * hcε

/-! ### The box -/

/-- The point of the cube at the time `p.2.1` on the arch `p.2.2`. -/
def archPoint (ε : ℝ) (R Z : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, R (archPlace ε p.2.1 p.2.2), Z (archHeight ε p.2.1 p.2.2))

section Box

variable {ε : ℝ} {R Z : ℝ → ℝ} (hε : 0 < ε) (hs : ∀ y, |deriv bendSide y| * (2 * ε) < 1)
  (hR : ContDiff ℝ ∞ R) (hR' : ∀ s, 0 < deriv R s) (hZ : ContDiff ℝ ∞ Z) (hZ' : ∀ h, 0 < deriv Z h)

include hε

/-- The arches fill space. -/
theorem surjective_archPoint (hR : Function.Surjective R) (hZ : Function.Surjective Z) :
    Function.Surjective (archPoint ε R Z) := by
  rintro ⟨d, y, z⟩
  obtain ⟨s, rfl⟩ := hR y
  obtain ⟨h, rfl⟩ := hZ z
  obtain ⟨t, rfl⟩ := exists_slant_eq hε s h
  obtain ⟨t', ht'⟩ := exists_slant_eq hε t (h - bendArch t)
  exact ⟨(d, t', h - bendArch t), by simp [archPoint, archPlace, archHeight, ht']⟩

include hs hR hR' hZ hZ'

/-- The arches are the coordinate lines of a positive map. -/
theorem isPositiveMap_archPoint : IsPositiveMap (archPoint ε R Z) univ := by
  have h1 := isPositiveMap_shearMid (g := slant ε) (contDiff_slant ε) (deriv_slant_pos hε hs)
  have h2 : IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + bendArch p.2.1)) univ :=
    isPositiveMap_shearTop (g := fun t u => u + bendArch t)
      (contDiff_snd.add (contDiff_bendArch.comp contDiff_fst)) fun t u => by
        rw [((hasDerivAt_id' u).add_const _).deriv]
        exact one_pos
  have h3 : IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, R (slant ε p.2.1 p.2.2), p.2.2)) univ :=
    isPositiveMap_shearMid (g := fun t h => R (slant ε t h)) (hR.comp (contDiff_slant ε))
      fun t h => by
        have hd := hasDerivAt_slant (ε := ε) (hasDerivAt_id' t) (hasDerivAt_const t h)
        have := (hR.differentiable (by simp) (slant ε t h)).hasDerivAt.comp t hd
        rw [show deriv (fun t => R (slant ε t h)) t = _ from this.deriv, ← hd.deriv]
        exact mul_pos (hR' _) (deriv_slant_pos hε hs t h)
  have h4 : IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, Z p.2.2)) univ :=
    isPositiveMap_shearTop (g := fun _ => Z) (hZ.comp contDiff_snd) fun _ => hZ'
  exact ((h4.comp_univ h3).comp_univ h2).comp_univ h1

/-- **The lines of the box are arches.** -/
theorem isArch_archPoint (hR1 : ∀ s, R (1 - s) = 1 - R s) {k : ℝ} (hk : 0 < k) (u : ℝ) :
    IsArch false fun τ => (1 / 2, R (archPlace ε (k * τ + (1 - k) / 2) u),
      2 * Z (archHeight ε (k * τ + (1 - k) / 2) u) - 1) := by
  have hRh : R (1 / 2) = 1 / 2 := by
    have := hR1 (1 / 2)
    norm_num at this ⊢
    linarith
  have hA0 : deriv bendArch (1 / 2) = 0 := by
    have h := deriv_comp_const_sub (f := bendArch) (a := 1) (x := 1 / 2)
    rw [funext bendArch_one_sub] at h
    norm_num at h ⊢
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, ∀ τ, t τ = k * τ + (1 - k) / 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ → ℝ, ∀ τ, s τ = slant ε (t τ) u := ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, ∀ τ, m τ = k * (1 - deriv bendSide (t τ) * saturate ε u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ τ, H τ = u + bendArch (s τ) := ⟨_, fun _ => rfl⟩
  have htd : ∀ τ, HasDerivAt t k τ := fun τ => by
    rw [funext ht]
    exact hasDerivAt_affine _ _ _
  have hmpos : ∀ τ, 0 < m τ := fun τ => by
    rw [hm]
    exact mul_pos hk (slant_slope_pos hε hs _ _)
  have hsd' : ∀ τ, HasDerivAt s (m τ) τ := fun τ => by
    rw [funext hsd, hm]
    exact (hasDerivAt_slant (htd τ) (hasDerivAt_const τ u)).congr_deriv (by ring)
  have hHd : ∀ τ, HasDerivAt H (deriv bendArch (s τ) * m τ) τ := fun τ => by
    rw [funext hH]
    exact ((contDiff_bendArch.differentiable (by simp) _).hasDerivAt.comp τ (hsd' τ)).const_add u
  have hzd : ∀ τ, HasDerivAt (fun τ => 2 * Z (H τ) - 1)
      (2 * (deriv Z (H τ) * (deriv bendArch (s τ) * m τ))) τ := fun τ =>
    (((hZ.differentiable (by simp) _).hasDerivAt.comp τ (hHd τ)).const_mul 2).sub_const 1
  have hyd : ∀ τ, HasDerivAt (fun τ => R (slant ε (s τ) (H τ))) _ τ := fun τ =>
    (hR.differentiable (by simp) _).hasDerivAt.comp τ (hasDerivAt_slant (hsd' τ) (hHd τ))
  have hγ : (fun τ => ((1 / 2 : ℝ), R (archPlace ε (k * τ + (1 - k) / 2) u),
      2 * Z (archHeight ε (k * τ + (1 - k) / 2) u) - 1)) =
        fun τ => ((1 / 2 : ℝ), R (slant ε (s τ) (H τ)), 2 * Z (H τ) - 1) := by
    funext τ
    simp only [archPlace, archHeight, hH, hsd, ht]
  have hd := fun τ => (hasDerivAt_const τ (1 / 2 : ℝ)).prodMk ((hyd τ).prodMk (hzd τ))
  have hth : t (1 / 2) = 1 / 2 := by rw [ht]; ring
  have hsh : s (1 / 2) = 1 / 2 := by rw [hsd, hth, slant_half]
  have hsm : StrictMono s := strictMono_of_hasDerivAt_pos hsd' hmpos
  have hRm := strictMono_of_deriv_pos hR'
  rw [hγ]
  have hout : outward false = -1 := rfl
  have hy : ∀ τ, R (slant ε (1 / 2) (H τ)) = 1 / 2 := fun τ => by rw [slant_half, hRh]
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : s τ < 1 / 2 := (hsm hτ.2).trans_eq hsh
    refine ⟨(hRm (strictMono_slant hε hs (H τ) h1)).trans_eq (hy τ), ?_⟩
    rw [(hd τ).deriv, hout]
    have := mul_pos (hZ' (H τ)) (mul_pos (deriv_bendArch_pos h1) (hmpos τ))
    linarith
  · have h1 : 1 / 2 < s τ := hsh.symm.trans_lt (hsm hτ.1)
    refine ⟨(hy τ).symm.trans_lt (hRm (strictMono_slant hε hs (H τ) h1)), ?_⟩
    rw [(hd τ).deriv, hout]
    have := mul_neg_of_pos_of_neg (hZ' (H τ))
      (mul_neg_of_neg_of_pos (deriv_bendArch_neg h1) (hmpos τ))
    linarith
  · simp only [hsh, hy]
  · rw [(hd _).deriv]
    simp only [hsh, hA0, bendSide_half]
    have := mul_pos (hR' (slant ε (1 / 2) (H (1 / 2)))) (mul_pos (hmpos (1 / 2))
      (slant_slope_pos hε hs (1 / 2) (H (1 / 2))))
    linarith
  · rw [(hd _).deriv]
    simp only [hsh, hA0, zero_mul, mul_zero]
  · have h1 : HasDerivAt (fun τ => deriv bendArch (s τ))
        (iteratedDeriv 2 bendArch (s (1 / 2)) * m (1 / 2)) (1 / 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.1 contDiff_bendArch).2.differentiable (by simp)
        _).hasDerivAt.comp (1 / 2 : ℝ) (hsd' _)
    have h2 : DifferentiableAt ℝ (fun τ => 2 * deriv Z (H τ) * m τ) (1 / 2) := by
      refine (((contDiff_infty_iff_deriv.1 hZ).2.differentiable (by simp) _).comp _
        (hHd _).differentiableAt).const_mul 2 |>.mul ?_
      rw [funext hm]
      exact ((((contDiff_infty_iff_deriv.1 contDiff_bendSide).2.differentiable (by simp) _).comp _
        (htd _).differentiableAt).mul_const _).const_sub 1 |>.const_mul k
    have h3 : HasDerivAt (fun τ => deriv bendArch (s τ) * (2 * deriv Z (H τ) * m τ)) _ (1 / 2) :=
      h1.mul h2.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun τ => 2 * Z (H τ) - 1) =
        fun τ => deriv bendArch (s τ) * (2 * deriv Z (H τ) * m τ) from
        funext fun τ => (hzd τ).deriv.trans (by ring), h3.deriv, hsh, hA0, zero_mul, add_zero, hout]
    have := mul_neg_of_neg_of_pos iteratedDeriv_two_bendArch
      (mul_pos (hmpos (1 / 2)) (mul_pos (hZ' (H (1 / 2))) (hmpos (1 / 2))))
    linarith

end Box

/-- The coordinates of the long box from the time and the arch. -/
theorem isPositiveMap_longCoords {A L : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hA' : ∀ c, 0 < deriv A c)
    (hL : ContDiff ℝ ∞ L) (hL' : ∀ t, 0 < deriv L t) :
    IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, A (-p.2.2), L p.2.1)) univ where
  contDiffOn := (contDiff_fst.prodMk ((hA.comp (contDiff_snd.comp contDiff_snd).neg).prodMk
    (hL.comp (contDiff_fst.comp contDiff_snd)))).contDiffOn
  injOn := by
    rintro ⟨d, t, u⟩ - ⟨d', t', u'⟩ - h
    simp only [Prod.mk.injEq] at h
    rw [h.1, (strictMono_of_deriv_pos hL').injective h.2.2,
      neg_injective ((strictMono_of_deriv_pos hA').injective h.2.1)]
  det_pos p _ := by
    have h1 := (hL.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst)
    have h2 := (hA.differentiable (by simp) (-p.2.2)).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).snd.neg)
    have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, A (-p.2.2), L p.2.1)) _ p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk (h2.prodMk h1)
    have := mul_pos (hL' p.2.1) (hA' (-p.2.2))
    simpa [det3, hf.fderiv] using this

/-! ### Bent boxes -/

/-- The map `β` bends the cube over a long box with the strip `x` across it and the heights `l` and
`r` of two coupons: two rectangles at one height of the cube, on the left and on the right, are the
rectangles over `l` and `r`, and the line of the long box over the place `y` of the left rectangle
is the arch `γ y` above the middle height. -/
structure IsBend (x l r : ℝ × ℝ) (β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S S' : ℝ → ℝ)
    (γ : ℝ → ℝ → ℝ × ℝ × ℝ) (ψ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  injOn : InjOn β (Icc 0 1)
  mem : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β q ∈ Icc (0 : ℝ × ℝ × ℝ) 1
  det_pos : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ β q (1, 0, 0)) (fderiv ℝ β q (0, 1, 0)) (fderiv ℝ β q (0, 0, 1))
  depth : ∀ d q, β (d, q) = (d, (β (0, q)).2)
  left : ∀ d, ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ z ∈ Icc (-(1 / 8) : ℝ) (5 / 8),
    β (d, y, z) = (d, x.1 + (4 * y - 1 / 2) * (x.2 - x.1), S z)
  right : ∀ d, ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ z ∈ Icc (-(1 / 8) : ℝ) (5 / 8),
    β (d, 1 - y, z) = (d, x.1 + (4 * y - 1 / 2) * (x.2 - x.1), S' z)
  contDiff_left : ContDiff ℝ ∞ S
  contDiff_right : ContDiff ℝ ∞ S'
  deriv_left : ∀ z, 0 < deriv S z
  deriv_right : ∀ z, deriv S' z < 0
  bottom : S 0 = 0 ∧ S' 0 = 1
  coupon_left : ∀ z ∈ Icc (0 : ℝ) 1, S ((1 + z) / 6) = l.1 + z * (l.2 - l.1)
  coupon_right : ∀ z ∈ Icc (0 : ℝ) 1, S' ((1 + z) / 6) = r.2 - z * (r.2 - r.1)
  isArch : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), IsArch false (γ y)
  contDiff_arch : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ContDiff ℝ ∞ (γ y) ∧ ContDiff ℝ ∞ (ψ y)
  arch_fst : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t, (γ y t).1 = 1 / 2
  arch_mem : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t ∈ Ioo (0 : ℝ) 1, γ y t ∈ openCube
  arch_ends : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8),
    γ y 0 = (1 / 2, y, 0) ∧ γ y 1 = (1 / 2, 1 - y, 0) ∧
      (∀ᶠ t in 𝓝 0, (γ y t).2.1 = y) ∧ ∀ᶠ t in 𝓝 1, (γ y t).2.1 = 1 - y
  arch_eq : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t ∈ Icc (0 : ℝ) 1,
    β ((γ y t).1, (γ y t).2.1, (1 + (γ y t).2.2) / 2) =
      (1 / 2, x.1 + (4 * y - 1 / 2) * (x.2 - x.1), ψ y t)
  deriv_arch : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t, 0 < deriv (ψ y) t
  arch_bottom : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ψ y 0 = S (1 / 2) ∧ ψ y 1 = S' (1 / 2)

/-- **There are bent boxes.** -/
theorem exists_isBend {x l r : ℝ × ℝ} (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1) :
    ∃ β S S' γ ψ, IsBend x l r β S S' γ ψ := by
  obtain ⟨ε, hε, hε', hs⟩ := exists_bendWidth
  obtain ⟨R, hR, hR', hRs, hR1, hR2⟩ := exists_rowProfile hε hε'
  obtain ⟨Z, hZ, hZ', hZs, hZ1, hZ2⟩ := exists_levelProfile hε
  obtain ⟨A, hA, hA', hA1, hA2⟩ := exists_acrossProfile hε hε' hx
  obtain ⟨L, hL, hL', hL1, hL2, hL3, hL4⟩ := exists_alongProfile hε hε' hl hlr hr
  obtain ⟨G, hG, hGF, hFG⟩ := exists_inverse_of_isPositiveMap
    (isPositiveMap_archPoint hε hs hR hR' hZ hZ') (surjective_archPoint hε hRs hZs)
  have hβ := (isPositiveMap_longCoords hA hA' hL hL').comp_univ hG
  have hRm := strictMono_of_deriv_pos hR'
  have hZm := strictMono_of_deriv_pos hZ'
  have hLm := strictMono_of_deriv_pos hL'
  -- the legs of the arches
  have hleg : ∀ d, ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ z ∈ Icc (-(1 / 8) : ℝ) (5 / 8),
      archPoint ε R Z (d, 1 / 6 + ε * z, ε - 16 / 3 * ε * y) = (d, y, z) := fun d y hy z hz => by
    have hy1 := mul_le_mul_of_nonneg_left hy.1 hε.le
    have hy2 := mul_le_mul_of_nonneg_left hy.2 hε.le
    have hz1 := mul_le_mul_of_nonneg_left hz.1 hε.le
    have hz2 := mul_le_mul_of_nonneg_left hz.2 hε.le
    have h1 : |1 / 6 + ε * z - 1 / 6| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |ε - 16 / 3 * ε * y| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [archPoint, archPlace_left hε hε' h1 h2, archHeight_left hε hε' h1 h2]
    rw [hR2 _ (by linarith), add_sub_cancel_left, hZ1 _ (by linarith),
      mul_div_cancel_left₀ _ hε.ne']
    congr 2
    field_simp
    ring
  have hleg' : ∀ d, ∀ y ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ z ∈ Icc (-(1 / 8) : ℝ) (5 / 8),
      archPoint ε R Z (d, 5 / 6 - ε * z, ε - 16 / 3 * ε * y) = (d, 1 - y, z) :=
    fun d y hy z hz => by
      have h := hleg d y hy z hz
      simp only [archPoint, Prod.mk.injEq] at h
      simp only [archPoint, show 5 / 6 - ε * z = 1 - (1 / 6 + ε * z) by ring, archPlace_one_sub,
        archHeight_one_sub, hR1, h.2.1, h.2.2]
  -- the times of an arch
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 / 3 - ε := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨hS, hS'⟩ := comp_affine_profile hL hL' hε (1 / 6)
  obtain ⟨hψ, hψ'⟩ := comp_affine_profile hL hL' hk0 ((1 - k) / 2)
  have hSr : ∀ z, HasDerivAt (fun z => L (-ε * z + 5 / 6)) (deriv L (-ε * z + 5 / 6) * -ε) z :=
    fun z => (hL.differentiable (by simp) _).hasDerivAt.comp z (hasDerivAt_affine (-ε) (5 / 6) z)
  have hu : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ε - 16 / 3 * ε * y ∈ Ico (-ε) ε := fun y hy => by
    have hy1 := mul_lt_mul_of_pos_left hy.1 hε
    have hy2 := mul_lt_mul_of_pos_left hy.2 hε
    constructor <;> linarith
  have hend : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t, k * t / ε ∈ Icc (-(5 / 8) : ℝ) (1 / 8) →
      R (archPlace ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)) = y ∧
        Z (archHeight ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)) = 1 / 2 + k * t / ε :=
    fun y hy t ht => by
      have h := hleg 0 y (Ioo_subset_Icc_self hy) (1 / 2 + k * t / ε)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show 1 / 6 + ε * (1 / 2 + k * t / ε) = k * t + (1 - k) / 2 by
        rw [hk]; field_simp; ring] at h
      simpa [archPoint] using h
  have hsym : ∀ t u, archPlace ε (k * (1 - t) + (1 - k) / 2) u =
      1 - archPlace ε (k * t + (1 - k) / 2) u ∧ archHeight ε (k * (1 - t) + (1 - k) / 2) u =
        archHeight ε (k * t + (1 - k) / 2) u := fun t u => by
    rw [show k * (1 - t) + (1 - k) / 2 = 1 - (k * t + (1 - k) / 2) by ring]
    exact ⟨archPlace_one_sub ε _ u, archHeight_one_sub ε _ u⟩
  have hR0 : R (1 / 6 - ε) = 0 := by rw [hR2 _ (by linarith), sub_self, mul_zero]
  have hZh : Z (ε / 2) = 1 / 2 := by rw [hZ1 _ (by linarith)]; field_simp
  have hZt : Z (1 / 3 + ε) < 1 := by rw [hZ2 _ (by linarith)]; linarith
  have hmem : ∀ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      R (archPlace ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)) ∈ Ioo (0 : ℝ) 1 ∧
        2 * Z (archHeight ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)) - 1 ∈ Ioo (0 : ℝ) 1 :=
    fun y hy t ht => by
      have hkt := mul_pos hk0 ht.1
      have hkt' := mul_le_mul_of_nonneg_left ht.2 hk0.le
      obtain ⟨h1, h2⟩ := mem_of_arch hε hε' hs (t := k * t + (1 - k) / 2)
        ⟨by linarith, by linarith⟩ (hu y hy)
      have h3 := hZm h1
      have h4 : archHeight ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y) ≤ 1 / 3 + ε := by
        rw [archHeight]
        linarith [bendArch_le (slant ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)), (hu y hy).2]
      have h5 := hRm h2.1
      have h6 := hRm.monotone h2.2
      have h7 := hR1 (1 / 2)
      norm_num at h6 h7 ⊢
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [hZm.monotone h4]⟩
  refine ⟨_, fun z => L (ε * z + 1 / 6), fun z => L (-ε * z + 5 / 6), fun y t => (1 / 2,
    R (archPlace ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)),
    2 * Z (archHeight ε (k * t + (1 - k) / 2) (ε - 16 / 3 * ε * y)) - 1),
    fun _ t => L (k * t + (1 - k) / 2),
    { contDiff := contDiffOn_univ.1 hβ.contDiffOn
      injOn := hβ.injOn.mono (subset_univ _)
      mem := ?_
      det_pos := fun q _ => hβ.det_pos q (mem_univ _)
      depth := ?_
      left := ?_
      right := ?_
      contDiff_left := hS
      contDiff_right := ?_
      deriv_left := hS'
      deriv_right := ?_
      bottom := ?_
      coupon_left := ?_
      coupon_right := ?_
      isArch := fun y _ => isArch_archPoint hε hs hR hR' hZ hZ' hR1 hk0 _
      contDiff_arch := ?_
      arch_fst := fun _ _ _ => rfl
      arch_mem := ?_
      arch_ends := ?_
      arch_eq := ?_
      deriv_arch := fun _ _ => hψ'
      arch_bottom := ?_ }⟩
  · intro q hq
    obtain ⟨⟨d, t, u⟩, rfl⟩ : ∃ p, archPoint ε R Z p = q := ⟨G q, hFG q⟩
    have h0 : 0 ≤ archHeight ε t u := hZm.le_iff_le.1
      ((hZ1 0 (by positivity)).trans (zero_div ε) |>.le.trans hq.1.2.2)
    have h1 : archHeight ε t u ≤ 1 / 2 + ε := hZm.le_iff_le.1
      (hq.2.2.2.trans (by rw [hZ2 _ (by linarith)]; norm_num))
    have h2 : archPlace ε t u ∈ Icc (1 / 6 - ε) (5 / 6 + ε) :=
      ⟨hRm.le_iff_le.1 (hR0.le.trans hq.1.2.1), hRm.le_iff_le.1 (hq.2.2.1.trans (by
        rw [show 5 / 6 + ε = 1 - (1 / 6 - ε) by ring, hR1, hR0]; norm_num))⟩
    have h3 := mem_of_archPlace hε hε' h0 h2
    have h4 := abs_le.1 (abs_slant_sub_le hε t u)
    have h5 : -(2 * ε) ≤ bendArch (slant ε t u) :=
      (le_min (by linarith [h3.1]) (by linarith [h3.2])).trans (min_le_bendArch _)
    have h6 := bendArch_le (slant ε t u)
    have h7 : archHeight ε t u = u + bendArch (slant ε t u) := rfl
    have h8 := hA1 (-u) ⟨by linarith, by linarith⟩
    rw [Function.comp_apply, hGF]
    exact ⟨⟨hq.1.1, h8.1, hL1.ge.trans (hLm.monotone h3.1)⟩, hq.2.1, h8.2,
      (hLm.monotone h3.2).trans hL2.le⟩
  · intro d q
    have h := hFG (0, q)
    have h1 : archPoint ε R Z (d, (G (0, q)).2) = (d, q) := Prod.ext rfl (Prod.ext_iff.1 h).2
    simp only [Function.comp_apply, ← h1, hGF]
  · intro d y hy z hz
    rw [Function.comp_apply, ← hleg d y hy z hz, hGF]
    simp only [neg_sub, hA2 y hy, add_comm]
  · intro d y hy z hz
    rw [Function.comp_apply, ← hleg' d y hy z hz, hGF]
    simp only [neg_sub, hA2 y hy]
    ring_nf
  · exact hL.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · intro z
    rw [(hSr z).deriv]
    exact mul_neg_of_pos_of_neg (hL' _) (neg_neg_of_pos hε)
  · simp only [mul_zero, zero_add]
    exact ⟨hL1, hL2⟩
  · exact fun z hz => (congrArg L (add_comm _ _)).trans (hL3 z hz)
  · exact fun z hz => (congrArg L (by ring)).trans (hL4 z hz)
  · exact fun y _ => ⟨contDiff_const.prodMk ((hR.comp ((contDiff_archPlace ε).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const |>.prodMk contDiff_const))).prodMk
        ((contDiff_const.mul (hZ.comp ((contDiff_archHeight ε).comp
          ((contDiff_const.mul contDiff_id).add contDiff_const |>.prodMk contDiff_const)))).sub
            contDiff_const)), hψ⟩
  · intro y hy t ht
    rcases le_or_gt t (1 / 2) with h | h
    · obtain ⟨h1, h2⟩ := hmem y hy t ⟨ht.1, h⟩
      exact ⟨⟨by norm_num, h1⟩, h2⟩
    · obtain ⟨h1, h2⟩ := hmem y hy (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [(hsym t _).1, hR1] at h1
      rw [(hsym t _).2] at h2
      exact ⟨⟨by norm_num, by linarith [h1.2], by linarith [h1.1]⟩, h2⟩
  · intro y hy
    have h0 := hend y hy 0 (by norm_num)
    have h1 := hsym 0 (ε - 16 / 3 * ε * y)
    rw [sub_zero] at h1
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), k * t / ε ∈ Icc (-(5 / 8) : ℝ) (1 / 8) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [h0.1, h0.2]
      norm_num
    · simp only [h1.1, h1.2, hR1, h0.1, h0.2]
      norm_num
    · filter_upwards [hev] with t ht using (hend y hy t ht).1
    · filter_upwards [(Continuous.tendsto' (f := fun t : ℝ => 1 - t) (by fun_prop) 1 0
        (by simp)).eventually hev] with t ht
      have h2 := (hend y hy (1 - t) ht).1
      rw [(hsym t _).1, hR1] at h2
      linarith
  · intro y hy t _
    have h := hGF (1 / 2, k * t + (1 - k) / 2, ε - 16 / 3 * ε * y)
    rw [archPoint] at h
    simp only [Function.comp_apply, add_sub_cancel, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), h,
      neg_sub, hA2 y (Ioo_subset_Icc_self hy)]
  · exact fun y _ => ⟨congrArg L (by rw [hk]; ring), congrArg L (by rw [hk]; ring)⟩

end FurtherNotions.KirbyCable

end
