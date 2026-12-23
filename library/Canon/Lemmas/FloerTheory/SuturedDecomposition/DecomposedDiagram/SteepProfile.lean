/-
An even profile above a given one, rising strictly from the middle.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The steep profile

A profile that is least on a band and rises outside has an even majorant with the same least
value, taken at the middle only, and with positive derivative above the middle.  Its inverse on
the upper half gives, at every level, the height up to which a point at that level is in the
model cut out by the profile.

## Main definitions

* `FarFloer.Sutured.IsBandProfile δ b`: the profile.
* `FarFloer.Sutured.steepProfile δ b`, `FarFloer.Sutured.profileHeight δ b`: the majorant and
  its inverse.

## Main results

* `FarFloer.Sutured.IsBandProfile.steepProfile_le_iff`
* `FarFloer.Sutured.IsBandProfile.continuousOn_profileHeight`
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

/-- A smooth profile that is least, with value `δ`, on the band `|h| ≤ 1/2`, rises outside with
derivative not zero and exceeds one by the height `3/4`. -/
structure IsBandProfile (δ : ℝ) (b : ℝ → ℝ) : Prop where
  /-- The least value is positive and small. -/
  delta_mem : δ ∈ Ioo (0 : ℝ) (1 / 8)
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ b
  /-- It is least on the band. -/
  eq_on_band : ∀ h, |h| ≤ 1 / 2 → b h = δ
  /-- It rises above the band. -/
  deriv_pos : ∀ h, 1 / 2 < h → 0 < deriv b h
  /-- It falls below the band. -/
  deriv_neg : ∀ h, h < -(1 / 2) → deriv b h < 0
  /-- It exceeds one by the height `3/4`. -/
  one_lt : 1 < b (3 / 4) ∧ 1 < b (-(3 / 4))

/-- The even majorant `b h + b (-h) - δ + δ h²` of a profile. -/
def steepProfile (δ : ℝ) (b : ℝ → ℝ) (h : ℝ) : ℝ := b h + b (-h) - δ + δ * h ^ 2

/-- The height in `[0, 3/4]` at which the even majorant takes a value. -/
def profileHeight (δ : ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  invFunOn (steepProfile δ b) (Icc 0 (3 / 4))

theorem steepProfile_neg (δ : ℝ) (b : ℝ → ℝ) (h : ℝ) :
    steepProfile δ b (-h) = steepProfile δ b h := by
  simp only [steepProfile, neg_neg, neg_sq]
  ring

theorem steepProfile_abs (δ : ℝ) (b : ℝ → ℝ) (h : ℝ) :
    steepProfile δ b |h| = steepProfile δ b h := by
  rcases abs_choice h with e | e <;> rw [e]
  exact steepProfile_neg δ b h

namespace IsBandProfile

variable {δ : ℝ} {b : ℝ → ℝ} (hb : IsBandProfile δ b)
include hb

theorem delta_le (h : ℝ) : δ ≤ b h := by
  rcases le_or_gt |h| (1 / 2) with h1 | h1
  · exact (hb.eq_on_band h h1).ge
  rcases lt_abs.1 h1 with h2 | h2
  · have hm : MonotoneOn b (Ici (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      hb.contDiff.continuous.continuousOn (hb.contDiff.differentiable (by simp)).differentiableOn
      fun x hx => (hb.deriv_pos x (by rwa [interior_Ici] at hx)).le
    exact (hb.eq_on_band _ (by norm_num)).ge.trans (hm self_mem_Ici h2.le h2.le)
  · have hm : AntitoneOn b (Iic (-(1 / 2))) := antitoneOn_of_deriv_nonpos (convex_Iic _)
      hb.contDiff.continuous.continuousOn (hb.contDiff.differentiable (by simp)).differentiableOn
      fun x hx => (hb.deriv_neg x (by rwa [interior_Iic] at hx)).le
    exact (hb.eq_on_band _ (by norm_num)).ge.trans
      (hm (show h ≤ -(1 / 2) by linarith) self_mem_Iic (by linarith))

theorem deriv_nonneg {h : ℝ} (h0 : 0 ≤ h) : 0 ≤ deriv b h := by
  rcases le_or_gt h (1 / 2) with h1 | h1
  · refine (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)).ge
    rw [hb.eq_on_band h (by rwa [abs_of_nonneg h0])]
    exact hb.delta_le x
  · exact (hb.deriv_pos h h1).le

theorem deriv_nonpos {h : ℝ} (h0 : h ≤ 0) : deriv b h ≤ 0 := by
  rcases le_or_gt (-(1 / 2)) h with h1 | h1
  · refine (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)).le
    rw [hb.eq_on_band h (by rw [abs_of_nonpos h0]; linarith)]
    exact hb.delta_le x
  · exact (hb.deriv_neg h h1).le

theorem contDiff_steepProfile : ContDiff ℝ ∞ (steepProfile δ b) :=
  ((hb.contDiff.add (hb.contDiff.comp contDiff_neg)).sub contDiff_const).add
    (contDiff_const.mul (contDiff_id.pow 2))

theorem le_steepProfile (h : ℝ) : b h ≤ steepProfile δ b h := by
  have h1 := hb.delta_le (-h)
  have h2 : 0 ≤ δ * h ^ 2 := mul_nonneg hb.delta_mem.1.le (sq_nonneg h)
  simp only [steepProfile]
  linarith

theorem steepProfile_of_abs_le {h : ℝ} (hh : |h| ≤ 1 / 2) :
    steepProfile δ b h = δ + δ * h ^ 2 := by
  simp only [steepProfile, hb.eq_on_band h hh, hb.eq_on_band (-h) (by rwa [abs_neg])]
  ring

theorem steepProfile_zero : steepProfile δ b 0 = δ := by
  rw [hb.steepProfile_of_abs_le (by norm_num)]
  ring

theorem hasDerivAt_steepProfile (h : ℝ) :
    HasDerivAt (steepProfile δ b) (deriv b h - deriv b (-h) + 2 * δ * h) h := by
  have hd := fun x => ((hb.contDiff.differentiable (by simp)) x).hasDerivAt
  have h1 : HasDerivAt (fun x => b (-x)) (deriv b (-h) * -1) h :=
    (hd (-h)).comp h (hasDerivAt_neg h)
  refine ((((hd h).add h1).sub_const δ).add ((hasDerivAt_pow 2 h).const_mul δ)).congr_deriv ?_
  push_cast
  ring

theorem deriv_steepProfile_pos {h : ℝ} (h0 : 0 < h) : 0 < deriv (steepProfile δ b) h := by
  rw [(hb.hasDerivAt_steepProfile h).deriv]
  nlinarith [hb.deriv_nonneg h0.le, hb.deriv_nonpos (neg_nonpos.2 h0.le), hb.delta_mem.1]

theorem deriv_steepProfile_neg {h : ℝ} (h0 : h < 0) : deriv (steepProfile δ b) h < 0 := by
  rw [(hb.hasDerivAt_steepProfile h).deriv]
  nlinarith [hb.deriv_nonpos h0.le, hb.deriv_nonneg (neg_nonneg.2 h0.le), hb.delta_mem.1]

theorem strictMonoOn_steepProfile : StrictMonoOn (steepProfile δ b) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hb.contDiff_steepProfile.continuous.continuousOn
    fun h hh => hb.deriv_steepProfile_pos (by rwa [interior_Ici] at hh)

theorem delta_le_steepProfile (h : ℝ) : δ ≤ steepProfile δ b h :=
  (hb.delta_le h).trans (hb.le_steepProfile h)

theorem one_lt_steepProfile : 1 < steepProfile δ b (3 / 4) :=
  hb.one_lt.1.trans_le (hb.le_steepProfile _)

/-- At every level in `[δ, 1]` there is one height in `[0, 3/4]`. -/
theorem profileHeight_spec {r : ℝ} (hr : r ∈ Icc δ 1) :
    profileHeight δ b r ∈ Icc (0 : ℝ) (3 / 4) ∧ steepProfile δ b (profileHeight δ b r) = r := by
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    hb.contDiff_steepProfile.continuous.continuousOn
    (show r ∈ Icc (steepProfile δ b 0) (steepProfile δ b (3 / 4)) from
      ⟨by rw [hb.steepProfile_zero]; exact hr.1, hr.2.trans hb.one_lt_steepProfile.le⟩)
  exact ⟨invFunOn_mem ⟨h, hh, he⟩, invFunOn_eq ⟨h, hh, he⟩⟩

/-- Below a level are the heights up to that of the level. -/
theorem steepProfile_le_iff {r : ℝ} (hr : r ∈ Icc δ 1) (h : ℝ) :
    steepProfile δ b h ≤ r ↔ |h| ≤ profileHeight δ b r := by
  obtain ⟨h1, h2⟩ := hb.profileHeight_spec hr
  rw [← steepProfile_abs δ b h]
  conv_lhs => rw [← h2]
  exact hb.strictMonoOn_steepProfile.le_iff_le (mem_Ici.2 (abs_nonneg h)) (mem_Ici.2 h1.1)

/-- The level of a height is attained at it only. -/
theorem steepProfile_eq_iff {r : ℝ} (hr : r ∈ Icc δ 1) (h : ℝ) :
    steepProfile δ b h = r ↔ |h| = profileHeight δ b r := by
  obtain ⟨h1, h2⟩ := hb.profileHeight_spec hr
  rw [← steepProfile_abs δ b h]
  conv_lhs => rw [← h2]
  exact hb.strictMonoOn_steepProfile.injOn.eq_iff (mem_Ici.2 (abs_nonneg h)) (mem_Ici.2 h1.1)

theorem profileHeight_delta : profileHeight δ b δ = 0 := by
  have hδ : δ ∈ Icc δ 1 := ⟨le_rfl, by linarith [hb.delta_mem.2]⟩
  obtain ⟨h1, h2⟩ := hb.profileHeight_spec hδ
  exact hb.strictMonoOn_steepProfile.injOn (mem_Ici.2 h1.1) self_mem_Ici
    (h2.trans hb.steepProfile_zero.symm)

/-- The height of a level is monotone. -/
theorem strictMonoOn_profileHeight : StrictMonoOn (profileHeight δ b) (Icc δ 1) :=
  fun r hr r' hr' hlt => by
    obtain ⟨h1, h2⟩ := hb.profileHeight_spec hr
    obtain ⟨h1', h2'⟩ := hb.profileHeight_spec hr'
    refine (hb.strictMonoOn_steepProfile.lt_iff_lt (mem_Ici.2 h1.1) (mem_Ici.2 h1'.1)).1 ?_
    rwa [h2, h2']

/-- The height of a level is continuous. -/
theorem continuousOn_profileHeight : ContinuousOn (profileHeight δ b) (Icc δ 1) := by
  have hδ := hb.delta_mem
  set A : Set ℝ := Icc 0 (3 / 4) ∩ steepProfile δ b ⁻¹' Icc δ 1
  have hA : IsCompact A := isCompact_Icc.inter_right
    (isClosed_Icc.preimage hb.contDiff_steepProfile.continuous)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let g : A → Icc δ 1 := fun h => ⟨steepProfile δ b h, h.2.2⟩
  have hg : Continuous g :=
    (hb.contDiff_steepProfile.continuous.comp continuous_subtype_val).subtype_mk _
  have hbij : Bijective g := by
    refine ⟨fun h h' he => Subtype.ext (hb.strictMonoOn_steepProfile.injOn h.2.1.1 h'.2.1.1
      (congrArg Subtype.val he)), fun r => ?_⟩
    obtain ⟨h1, h2⟩ := hb.profileHeight_spec r.2
    exact ⟨⟨_, h1, show steepProfile δ b _ ∈ Icc δ 1 by rw [h2]; exact r.2⟩, Subtype.ext h2⟩
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hg
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp G.symm.continuous).congr fun r => ?_
  have he : steepProfile δ b (G.symm r : A) = r := congrArg Subtype.val (G.apply_symm_apply r)
  obtain ⟨h1, h2⟩ := hb.profileHeight_spec r.2
  exact hb.strictMonoOn_steepProfile.injOn (G.symm r).2.1.1 h1.1 (he.trans h2.symm)

/-- From the level `1/4` on the height is at least `1/2`. -/
theorem half_le_profileHeight {r : ℝ} (hr : r ∈ Icc (1 / 4 : ℝ) 1) :
    1 / 2 ≤ profileHeight δ b r := by
  have hr' : r ∈ Icc δ 1 := ⟨by linarith [hb.delta_mem.2, hr.1], hr.2⟩
  refine (le_abs_self _).trans ((hb.steepProfile_le_iff hr' (1 / 2)).1 ?_)
  rw [hb.steepProfile_of_abs_le (by norm_num)]
  linarith [hr.1, hb.delta_mem.2]

end IsBandProfile

end FarFloer.Sutured

end
