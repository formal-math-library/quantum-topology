/-
Heights outside a slab measured by a smooth function flat on the slab.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Heights outside a slab

The height `Knot.slabHeight t` is smooth, zero exactly on `[0, 1]`, with derivative nowhere zero
outside, and tends to infinity in both directions.  A height `t` is recovered from the nearest
point `Knot.slabClamp t` of `[0, 1]` and `slabHeight t` by `Knot.slabUnclamp`.

## Main results

* `Knot.slabUnclamp_clamp`, `Knot.slabClamp_unclamp`, `Knot.slabHeight_unclamp`: the two maps are
  inverse to one another.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot

/-- A smooth function, zero on `(-∞, 0]` and increasing to infinity afterwards. -/
def endGrowth (s : ℝ) : ℝ := s * expNegInvGlue s

/-- The growth function is smooth. -/
theorem contDiff_endGrowth : ContDiff ℝ ∞ endGrowth := contDiff_id.mul expNegInvGlue.contDiff

/-- The growth function vanishes on `(-∞, 0]`. -/
theorem endGrowth_of_nonpos {s : ℝ} (hs : s ≤ 0) : endGrowth s = 0 := by
  simp [endGrowth, expNegInvGlue.zero_of_nonpos hs]

/-- The growth function is positive on `(0, ∞)`. -/
theorem endGrowth_pos {s : ℝ} (hs : 0 < s) : 0 < endGrowth s :=
  mul_pos hs (expNegInvGlue.pos_of_pos hs)

/-- The growth function is nonnegative. -/
theorem endGrowth_nonneg (s : ℝ) : 0 ≤ endGrowth s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [endGrowth_of_nonpos hs]
  · exact (endGrowth_pos hs).le

/-- The derivative of the growth function is positive on `(0, ∞)`. -/
theorem deriv_endGrowth_pos {s : ℝ} (hs : 0 < s) : 0 < deriv endGrowth s := by
  have hd : DifferentiableAt ℝ expNegInvGlue s :=
    (expNegInvGlue.contDiff (n := 1)).differentiable (by simp) s
  have h : HasDerivAt endGrowth (1 * expNegInvGlue s + s * deriv expNegInvGlue s) s :=
    (hasDerivAt_id s).mul hd.hasDerivAt
  rw [h.deriv, one_mul]
  exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hs)
    (mul_nonneg hs.le expNegInvGlue.monotone.deriv_nonneg)

/-- The growth function continued to an increasing bijection of the line. -/
def endGrowthLine (s : ℝ) : ℝ := endGrowth s + min s 0

/-- The continued function is strictly increasing. -/
theorem strictMono_endGrowthLine : StrictMono endGrowthLine := by
  intro a b hab
  simp only [endGrowthLine]
  rcases le_or_gt b 0 with hb | hb
  · rw [endGrowth_of_nonpos hb, endGrowth_of_nonpos (hab.le.trans hb), min_eq_left hb,
      min_eq_left (hab.le.trans hb)]
    linarith
  rw [min_eq_right hb.le, add_zero]
  rcases le_or_gt a 0 with ha | ha
  · rw [endGrowth_of_nonpos ha, zero_add, min_eq_left ha]
    linarith [endGrowth_pos hb]
  · rw [min_eq_right ha.le, add_zero, endGrowth, endGrowth]
    exact mul_lt_mul hab (expNegInvGlue.monotone hab.le) (expNegInvGlue.pos_of_pos ha) hb.le

/-- The growth function tends to infinity. -/
theorem tendsto_endGrowth_atTop : Tendsto endGrowth atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hs) (zero_le_one.trans hs))
    (tendsto_id.atTop_mul_const (expNegInvGlue.pos_of_pos one_pos))

/-- The continued function is onto. -/
theorem surjective_endGrowthLine : Function.Surjective endGrowthLine := by
  refine (contDiff_endGrowth.continuous.add (continuous_id.min continuous_const)).surjective ?_ ?_
  · exact tendsto_endGrowth_atTop.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      simp [min_eq_right hs])
  · exact tendsto_id.congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      simp [min_eq_left hs, endGrowth_of_nonpos hs])

/-- The inverse of the growth function. -/
def endGrowthInv : ℝ ≃o ℝ :=
  (strictMono_endGrowthLine.orderIsoOfSurjective _ surjective_endGrowthLine).symm

/-- The inverse is continuous. -/
theorem continuous_endGrowthInv : Continuous endGrowthInv := endGrowthInv.continuous

/-- The inverse inverts the growth function. -/
theorem endGrowthInv_endGrowth {s : ℝ} (hs : 0 ≤ s) : endGrowthInv (endGrowth s) = s := by
  have h : endGrowthLine s = endGrowth s := by simp [endGrowthLine, min_eq_right hs]
  rw [← h]
  exact
    (strictMono_endGrowthLine.orderIsoOfSurjective _ surjective_endGrowthLine).symm_apply_apply s

/-- The inverse vanishes at zero. -/
theorem endGrowthInv_zero : endGrowthInv 0 = 0 := by
  simpa [endGrowth_of_nonpos le_rfl] using endGrowthInv_endGrowth (le_refl (0 : ℝ))

/-- The inverse is nonnegative on `[0, ∞)`. -/
theorem endGrowthInv_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ endGrowthInv v :=
  endGrowthInv_zero ▸ endGrowthInv.monotone hv

/-- The growth function inverts the inverse. -/
theorem endGrowth_endGrowthInv {v : ℝ} (hv : 0 ≤ v) : endGrowth (endGrowthInv v) = v := by
  have h := (strictMono_endGrowthLine.orderIsoOfSurjective _
    surjective_endGrowthLine).apply_symm_apply v
  rw [StrictMono.coe_orderIsoOfSurjective] at h
  change endGrowthLine (endGrowthInv v) = v at h
  rwa [endGrowthLine, min_eq_right (endGrowthInv_nonneg hv), add_zero] at h

/-- The height outside the slab. -/
def slabHeight (t : ℝ) : ℝ := endGrowth (t - 1) + endGrowth (-t)

/-- The height is smooth. -/
theorem contDiff_slabHeight : ContDiff ℝ ∞ slabHeight :=
  (contDiff_endGrowth.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_endGrowth.comp contDiff_neg)

/-- The height is nonnegative. -/
theorem slabHeight_nonneg (t : ℝ) : 0 ≤ slabHeight t :=
  add_nonneg (endGrowth_nonneg _) (endGrowth_nonneg _)

/-- The height vanishes on the slab. -/
theorem slabHeight_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : slabHeight t = 0 := by
  simp [slabHeight, endGrowth_of_nonpos (sub_nonpos.2 ht.2),
    endGrowth_of_nonpos (neg_nonpos.2 ht.1)]

/-- The height below the slab. -/
theorem slabHeight_of_nonpos {t : ℝ} (ht : t ≤ 0) : slabHeight t = endGrowth (-t) := by
  simp [slabHeight, endGrowth_of_nonpos (show t - 1 ≤ 0 by linarith)]

/-- The height above the slab. -/
theorem slabHeight_of_one_le {t : ℝ} (ht : 1 ≤ t) : slabHeight t = endGrowth (t - 1) := by
  simp [slabHeight, endGrowth_of_nonpos (show -t ≤ 0 by linarith)]

/-- Outside the slab the height has non-zero derivative. -/
theorem deriv_slabHeight_ne_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : deriv slabHeight t ≠ 0 := by
  have hd : ∀ s, DifferentiableAt ℝ endGrowth s := contDiff_endGrowth.differentiable (by simp)
  rcases lt_or_ge t 0 with h | h
  · have he : slabHeight =ᶠ[𝓝 t] fun s => endGrowth (-s) := by
      filter_upwards [Iio_mem_nhds h] with s hs using slabHeight_of_nonpos (le_of_lt hs)
    rw [he.deriv_eq, deriv_comp_neg]
    exact neg_ne_zero.2 (deriv_endGrowth_pos (neg_pos.2 h)).ne'
  · have h1 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
    have he : slabHeight =ᶠ[𝓝 t] fun s => endGrowth (s - 1) := by
      filter_upwards [Ioi_mem_nhds h1] with s hs using slabHeight_of_one_le (le_of_lt hs)
    rw [he.deriv_eq, deriv_comp_sub_const]
    exact (deriv_endGrowth_pos (sub_pos.2 h1)).ne'

/-- The nearest height in the slab. -/
def slabClamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Clamping is continuous. -/
theorem continuous_slabClamp : Continuous slabClamp := by
  unfold slabClamp
  fun_prop

/-- The nearest height is in the slab. -/
theorem slabClamp_mem (t : ℝ) : slabClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Below the slab the nearest height is `0`. -/
theorem slabClamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : slabClamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

/-- Above the slab the nearest height is `1`. -/
theorem slabClamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : slabClamp t = 1 := by
  simp [slabClamp, min_eq_left ht]

/-- In the slab the nearest height is the height. -/
theorem slabClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : slabClamp t = t := by
  simp [slabClamp, min_eq_right ht.2, max_eq_right ht.1]

/-- A function which does not change with the height outside the slab only depends on the nearest
height in the slab. -/
theorem eq_slabClamp {X Y : Type*} {f : X × ℝ → Y} (h₀ : ∀ x t, t ≤ 0 → f (x, t) = f (x, 0))
    (h₁ : ∀ x t, 1 ≤ t → f (x, t) = f (x, 1)) (x : X) (t : ℝ) :
    f (x, slabClamp t) = f (x, t) := by
  rcases le_or_gt t 0 with h | h
  · rw [slabClamp_of_nonpos h, h₀ x t h]
  rcases le_or_gt 1 t with h' | h'
  · rw [slabClamp_of_one_le h', h₁ x t h']
  · rw [slabClamp_of_mem ⟨h.le, h'.le⟩]

/-- The pairs of a height in the slab and a height outside which come from heights. -/
def slabPairs : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ (q.2 = 0 ∨ q.1 = 0 ∨ q.1 = 1)}

/-- The height with given nearest height in the slab and given height outside. -/
def slabUnclamp (q : ℝ × ℝ) : ℝ :=
  if q.1 ≤ 1 / 2 then q.1 - endGrowthInv q.2 else q.1 + endGrowthInv q.2

/-- The pair of a height. -/
theorem slabPairs_mem (t : ℝ) : (slabClamp t, slabHeight t) ∈ slabPairs := by
  refine ⟨slabClamp_mem t, slabHeight_nonneg t, ?_⟩
  rcases le_or_gt t 0 with h | h
  · exact Or.inr (Or.inl (slabClamp_of_nonpos h))
  rcases le_or_gt 1 t with h' | h'
  · exact Or.inr (Or.inr (slabClamp_of_one_le h'))
  · exact Or.inl (slabHeight_of_mem ⟨h.le, h'.le⟩)

/-- A height is recovered from its pair. -/
theorem slabUnclamp_clamp (t : ℝ) : slabUnclamp (slabClamp t, slabHeight t) = t := by
  rcases le_or_gt t 0 with h | h
  · simp [slabUnclamp, slabClamp_of_nonpos h, slabHeight_of_nonpos h,
      endGrowthInv_endGrowth (neg_nonneg.2 h)]
  rcases le_or_gt 1 t with h' | h'
  · simp [slabUnclamp, slabClamp_of_one_le h', slabHeight_of_one_le h',
      endGrowthInv_endGrowth (sub_nonneg.2 h'), show ¬(1 : ℝ) ≤ 2⁻¹ by norm_num]
  · simp [slabUnclamp, slabClamp_of_mem ⟨h.le, h'.le⟩, slabHeight_of_mem ⟨h.le, h'.le⟩,
      endGrowthInv_zero]

/-- The nearest height of an unclamped pair. -/
theorem slabClamp_unclamp {q : ℝ × ℝ} (hq : q ∈ slabPairs) : slabClamp (slabUnclamp q) = q.1 := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hi := endGrowthInv_nonneg h2
  rcases h3 with h | h | h
  · simp [slabUnclamp, h, endGrowthInv_zero, slabClamp_of_mem h1]
  · simp [slabUnclamp, h, slabClamp_of_nonpos (neg_nonpos.2 hi)]
  · simp [slabUnclamp, h, show ¬(1 : ℝ) ≤ 2⁻¹ by norm_num,
      slabClamp_of_one_le (le_add_of_nonneg_right hi)]

/-- The height outside the slab of an unclamped pair. -/
theorem slabHeight_unclamp {q : ℝ × ℝ} (hq : q ∈ slabPairs) : slabHeight (slabUnclamp q) = q.2 := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hi := endGrowthInv_nonneg h2
  rcases h3 with h | h | h
  · simp [slabUnclamp, h, endGrowthInv_zero, slabHeight_of_mem h1]
  · simp [slabUnclamp, h, slabHeight_of_nonpos (neg_nonpos.2 hi), endGrowth_endGrowthInv h2]
  · simp [slabUnclamp, h, show ¬(1 : ℝ) ≤ 2⁻¹ by norm_num,
      slabHeight_of_one_le (le_add_of_nonneg_right hi), endGrowth_endGrowthInv h2]

/-- Unclamping is continuous on the pairs. -/
theorem continuousOn_slabUnclamp : ContinuousOn slabUnclamp slabPairs := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.if_le ?_ ?_ (continuous_fst.comp continuous_subtype_val) continuous_const ?_
  · exact (continuous_fst.comp continuous_subtype_val).sub
      (continuous_endGrowthInv.comp (continuous_snd.comp continuous_subtype_val))
  · exact (continuous_fst.comp continuous_subtype_val).add
      (continuous_endGrowthInv.comp (continuous_snd.comp continuous_subtype_val))
  · rintro ⟨q, -, -, h3⟩ (hq : q.1 = 1 / 2)
    rcases h3 with h | h | h
    · simp [h, endGrowthInv_zero]
    · norm_num [h] at hq
    · norm_num [h] at hq

/-- Below a bound of the height the heights are bounded. -/
theorem abs_le_of_slabHeight_le {t B : ℝ} (h : slabHeight t ≤ B) :
    |t| ≤ 1 + endGrowthInv (max B 0) := by
  have hB : slabHeight t ≤ max B 0 := h.trans (le_max_left _ _)
  have hm := endGrowthInv.monotone hB
  have hn := endGrowthInv_nonneg (le_max_right B 0)
  rw [abs_le]
  rcases le_or_gt t 0 with h' | h'
  · rw [slabHeight_of_nonpos h', endGrowthInv_endGrowth (neg_nonneg.2 h')] at hm
    constructor <;> linarith
  rcases le_or_gt 1 t with h'' | h''
  · rw [slabHeight_of_one_le h'', endGrowthInv_endGrowth (sub_nonneg.2 h'')] at hm
    constructor <;> linarith
  · constructor <;> linarith

end Knot

end
