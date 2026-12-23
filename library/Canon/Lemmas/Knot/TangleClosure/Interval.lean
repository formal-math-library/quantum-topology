/-
Inverses and cut-offs on closed intervals.
-/
import Canon.Lemmas.Knot.TangleClosure.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth changes of parameter on an interval

## Main results

* `Knot.exists_inverse_of_derivWithin_pos`: the smooth inverse of an increasing immersion of a
  closed interval.
* `Knot.exists_height_reparam`: a parameter that is proportional to a height near both ends.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- A function on an interval with positive derivative there is strictly increasing. -/
theorem strictMonoOn_of_derivWithin_pos_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) : StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hpos x (Ioo_subset_Icc_self hx)

/-- **The inverse of an increasing immersion of an interval is smooth.** -/
theorem exists_inverse_of_derivWithin_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc (f a) (f b)) ∧
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧ (∀ y ∈ Icc (f a) (f b), f (g y) = y) ∧
      (∀ x ∈ Icc a b, g (f x) = x) ∧ f a < f b ∧
      ∀ y ∈ Icc (f a) (f b), 0 < derivWithin g (Icc (f a) (f b)) y := by
  have hd : DifferentiableOn ℝ f (Icc a b) := hf.differentiableOn (by simp)
  have hmono := strictMonoOn_of_derivWithin_pos_Icc hd hpos
  have hlt : f a < f b := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hsurj : SurjOn f (Icc a b) (Icc (f a) (f b)) := intermediate_value_Icc hab.le hf.continuousOn
  have hs' : ∀ y ∈ Icc (f a) (f b), ∃ x ∈ Icc a b, f x = y := fun y hy => hsurj hy
  choose! g hg hfg using hs'
  have hgf : ∀ x ∈ Icc a b, g (f x) = x := fun x hx => by
    have hmem : f x ∈ Icc (f a) (f b) :=
      ⟨hmono.monotoneOn (left_mem_Icc.2 hab.le) hx hx.1,
        hmono.monotoneOn hx (right_mem_Icc.2 hab.le) hx.2⟩
    exact hmono.injOn (hg _ hmem) hx (hfg _ hmem)
  have hcont : ContinuousOn g (Icc (f a) (f b)) :=
    continuousOn_of_comp_injOn_compact isCompact_Icc hf.continuousOn hmono.injOn hg
      (continuousOn_id.congr hfg)
  have hsm : ContDiffOn ℝ ∞ g (Icc (f a) (f b)) := fun y hy =>
    hf.contDiffWithinAt_of_leftInverse (by simp) (uniqueDiffOn_Icc hab) hcont hg
      (fun z hz => hfg z hz) hy
      ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ (hpos _ (hg y hy)).ne'), by
        ext
        simp [derivWithin]⟩
  refine ⟨g, hsm, hg, hfg, hgf, hlt, fun y hy => ?_⟩
  have hcomp := ((hd _ (hg y hy)).hasDerivWithinAt.comp y
    (hsm.differentiableOn (by simp) y hy).hasDerivWithinAt hg).derivWithin
      (uniqueDiffOn_Icc hlt y hy)
  rw [Function.comp_def] at hcomp
  rw [derivWithin_congr (f := id) (fun z hz => hfg z hz) (hfg y hy),
    derivWithin_id _ _ (uniqueDiffOn_Icc hlt y hy)] at hcomp
  have := hpos _ (hg y hy)
  by_contra hle
  nlinarith [hcomp, not_lt.1 hle]

/-- A cut-off that is `1` up to `a`, `0` from `b` on and does not increase. -/
def cutoff (a b : ℝ) (x : ℝ) : ℝ := Real.smoothTransition ((b - x) / (b - a))

theorem contDiff_cutoff (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem cutoff_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : cutoff a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem cutoff_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : cutoff a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cutoff_mem_Icc (a b x : ℝ) : cutoff a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_cutoff_nonpos {a b : ℝ} (hab : a < b) (x : ℝ) : deriv (cutoff a b) x ≤ 0 :=
  (Real.smoothTransition.monotone.comp_antitone fun _ _ h =>
    div_le_div_of_nonneg_right (by linarith) (by linarith)).deriv_nonpos

/-- A height that starts at `0` and ends at `1` with positive slope at both ends has a uniform
slope bound and an end zone. -/
theorem exists_slope_bound {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 1))
    (h0 : 0 < derivWithin h (Icc 0 1) 0) (h1 : 0 < derivWithin h (Icc 0 1) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∃ K : ℝ, 0 < K ∧
      (∀ x ∈ Icc (0 : ℝ) (2 * δ), 0 < derivWithin h (Icc 0 1) x) ∧
      (∀ x ∈ Icc (1 - 2 * δ) 1, 0 < derivWithin h (Icc 0 1) x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin h (Icc 0 1) x| ≤ K := by
  have hc : ContinuousOn (derivWithin h (Icc 0 1)) (Icc 0 1) :=
    hh.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousWithinAt_iff.1 (hc 0 (left_mem_Icc.2 zero_le_one)) _ h0
  obtain ⟨r2, hr2, hr2'⟩ :=
    Metric.continuousWithinAt_iff.1 (hc 1 (right_mem_Icc.2 zero_le_one)) _ h1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨min (1 / 8) (min (r / 4) (r2 / 4)), by positivity, min_le_left _ _, max K 1,
    by positivity, fun x hx => ?_, fun x hx => ?_,
    fun x hx => (hK x hx).trans (le_max_left _ _)⟩
  · have hδ : min (1 / 8) (min (r / 4) (r2 / 4)) ≤ r / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ8 : min (1 / 8 : ℝ) (min (r / 4) (r2 / 4)) ≤ 1 / 8 := min_le_left _ _
    have := hr' (x := x) ⟨hx.1, by linarith [hx.2]⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  · have hδ : min (1 / 8) (min (r / 4) (r2 / 4)) ≤ r2 / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hδ8 : min (1 / 8 : ℝ) (min (r / 4) (r2 / 4)) ≤ 1 / 8 := min_le_left _ _
    have := hr2' (x := x) ⟨by linarith [hx.1], hx.2⟩
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]

/-- A bound on the slope bounds the rise over an interval. -/
theorem abs_sub_le_of_derivWithin_bound {h : ℝ → ℝ} {K : ℝ}
    (hh : DifferentiableOn ℝ h (Icc 0 1))
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin h (Icc 0 1) x| ≤ K) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : |h y - h x| ≤ K * |y - x| := by
  simpa [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hh (fun z hz => hK z hz) hx hy

/-- **A parameter proportional to the height near both ends.**  For a height with positive slope at
both ends there are a slope `K` and an increasing change of parameter `φ` of `[0, 1]` after which
the height is `K s` near `0` and `1 - K (1 - s)` near `1`. -/
theorem exists_height_reparam {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (h0 : h 0 = 0)
    (h1 : h 1 = 1) (hd0 : 0 < derivWithin h (Icc 0 1) 0) (hd1 : 0 < derivWithin h (Icc 0 1) 1) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) s) ∧
      SurjOn φ (Icc 0 1) (Icc 0 1) ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
        (∀ s ∈ Icc (0 : ℝ) η, h (φ s) = K * s) ∧
        ∀ s ∈ Icc (1 - η) 1, h (φ s) = 1 - K * (1 - s) := by
  obtain ⟨δ, hδ, hδ8, K₀, hK₀, hpos0, hpos1, hbd⟩ := exists_slope_bound hh hd0 hd1
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  have hKpos : 0 < K := hK₀.trans_le hK
  have hd : DifferentiableOn ℝ h (Icc 0 1) := hh.differentiableOn (by simp)
  set c0 := cutoff δ (2 * δ)
  set c1 : ℝ → ℝ := fun x => cutoff δ (2 * δ) (1 - x) with hc1
  set ψ : ℝ → ℝ := fun x =>
    x + c0 x * (h x / K - x) + c1 x * (1 - (1 - h x) / K - x) with hψ
  have hψs : ContDiffOn ℝ ∞ ψ (Icc 0 1) :=
    (contDiffOn_id.add ((contDiff_cutoff _ _).contDiffOn.mul
      ((hh.div_const K).sub contDiffOn_id))).add
      (((contDiff_cutoff _ _).comp (contDiff_const.sub contDiff_id)).contDiffOn.mul
        ((contDiffOn_const.sub ((contDiffOn_const.sub hh).div_const K)).sub contDiffOn_id))
  have h2δ : δ < 2 * δ := by linarith
  have hposψ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < derivWithin ψ (Icc 0 1) x := by
    intro x hx
    set d := derivWithin h (Icc 0 1) x with hd'
    set e0 := deriv c0 x with he0
    set e1 := deriv (cutoff δ (2 * δ)) (1 - x) with he1
    have hcd : ∀ y, HasDerivAt (cutoff δ (2 * δ)) (deriv (cutoff δ (2 * δ)) y) y := fun y =>
      ((contDiff_cutoff δ (2 * δ)).differentiable (by simp) y).hasDerivAt
    have hh' : HasDerivWithinAt h d (Icc 0 1) x := (hd x hx).hasDerivWithinAt
    have hc1' : HasDerivAt c1 (-e1) x := by
      have := (hcd (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1)
      rw [mul_neg_one] at this
      exact this
    have hψ' : HasDerivWithinAt ψ (1 + (e0 * (h x / K - x) + c0 x * (d / K - 1)) +
        (-e1 * (1 - (1 - h x) / K - x) + c1 x * (d / K - 1))) (Icc 0 1) x := by
      have hA := (hcd x).hasDerivWithinAt.mul ((hh'.div_const K).sub (hasDerivWithinAt_id x _))
      have hB := hc1'.hasDerivWithinAt.mul
        ((((hh'.const_sub 1).div_const K).const_sub 1).sub (hasDerivWithinAt_id x _))
      refine (((hasDerivWithinAt_id x _).add hA).add hB).congr_deriv ?_
      simp only [neg_div, neg_neg, Pi.sub_apply, id_eq]
      rfl
    rw [hψ'.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    have hA0 : h x / K - x ≤ 0 := by
      have hb := abs_sub_le_of_derivWithin_bound hd hbd (left_mem_Icc.2 zero_le_one) hx
      rw [h0, sub_zero, sub_zero, abs_of_nonneg hx.1] at hb
      rw [sub_nonpos, div_le_iff₀ hKpos]
      calc h x ≤ |h x| := le_abs_self _
        _ ≤ K₀ * x := hb
        _ ≤ x * K := by nlinarith [hx.1]
    have hA1 : 0 ≤ 1 - (1 - h x) / K - x := by
      have hb := abs_sub_le_of_derivWithin_bound hd hbd hx (right_mem_Icc.2 zero_le_one)
      rw [h1, abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)] at hb
      have : (1 - h x) / K ≤ 1 - x := by
        rw [div_le_iff₀ hKpos]
        calc 1 - h x ≤ |1 - h x| := le_abs_self _
          _ ≤ K₀ * (1 - x) := hb
          _ ≤ (1 - x) * K := by nlinarith [hx.2]
      linarith
    have hn0 : 0 ≤ e0 * (h x / K - x) :=
      mul_nonneg_of_nonpos_of_nonpos (deriv_cutoff_nonpos h2δ x) hA0
    have hn1 : 0 ≤ -e1 * (1 - (1 - h x) / K - x) :=
      mul_nonneg (neg_nonneg.2 (deriv_cutoff_nonpos h2δ _)) hA1
    have hz : c0 x = 0 ∨ c1 x = 0 := by
      rcases le_total x (1 / 2) with h | h
      · exact Or.inr (cutoff_of_ge h2δ (by linarith))
      · exact Or.inl (cutoff_of_ge h2δ (by linarith))
    have hm0 := cutoff_mem_Icc δ (2 * δ) x
    have hm1 := cutoff_mem_Icc δ (2 * δ) (1 - x)
    have hkey : 0 < 1 + (c0 x + c1 x) * (d / K - 1) := by
      have hle : c0 x + c1 x ≤ 1 := by
        rcases hz with h | h
        · rw [h, zero_add]; exact hm1.2
        · rw [h, add_zero]; exact hm0.2
      rcases (add_nonneg hm0.1 hm1.1).eq_or_lt with hzero | hgt
      · have hsum : c0 x + c1 x = 0 := hzero.symm
        rw [hsum]; norm_num
      · have hdpos : 0 < d := by
          by_contra hnd
          have hx0 : ¬ x ≤ 2 * δ := fun h => hnd (hpos0 x ⟨hx.1, h⟩)
          have hx1 : ¬ 1 - 2 * δ ≤ x := fun h => hnd (hpos1 x ⟨h, hx.2⟩)
          have e1' : c0 x = 0 := cutoff_of_ge h2δ (le_of_not_ge hx0)
          have e2' : c1 x = 0 := cutoff_of_ge h2δ (by linarith)
          have hz0 : c0 x + c1 x = 0 := by rw [e1', e2', add_zero]
          exact hgt.ne' hz0
        have hdK : 0 < d / K := div_pos hdpos hKpos
        have heq : 1 + (c0 x + c1 x) * (d / K - 1) =
            (1 - (c0 x + c1 x)) + (c0 x + c1 x) * (d / K) := by ring
        rw [heq]
        exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hgt hdK)
    linarith [show (c0 x + c1 x) * (d / K - 1) = c0 x * (d / K - 1) + c1 x * (d / K - 1) by ring]
  have hψ0 : ψ 0 = 0 := by
    simp [hψ, hc1, h0, cutoff_of_ge h2δ (show 2 * δ ≤ (1 : ℝ) by linarith)]
  have hψ1 : ψ 1 = 1 := by
    simp [hψ, c0, h1, cutoff_of_ge h2δ (show 2 * δ ≤ (1 : ℝ) by linarith)]
  obtain ⟨φ, hφ, hφm, hψφ, hφψ, -, hφd⟩ :=
    exists_inverse_of_derivWithin_pos zero_lt_one hψs hposψ
  rw [hψ0, hψ1] at hφ hφm hψφ hφd
  have hφ0 : φ 0 = 0 := by have := hφψ 0 (left_mem_Icc.2 zero_le_one); rwa [hψ0] at this
  have hφ1 : φ 1 = 1 := by have := hφψ 1 (right_mem_Icc.2 zero_le_one); rwa [hψ1] at this
  refine ⟨φ, hφ, hφm, hφ0, hφ1, hφd, ?_, ?_⟩
  · have := intermediate_value_Icc zero_le_one hφ.continuousOn
    rwa [hφ0, hφ1] at this
  have hv0 : ∀ x ∈ Icc (0 : ℝ) δ, ψ x = h x / K := fun x hx => by
    simp only [hψ, c0, hc1, cutoff_of_le h2δ hx.2,
      cutoff_of_ge h2δ (show 2 * δ ≤ 1 - x by linarith [hx.2])]
    ring
  have hv1 : ∀ x ∈ Icc (1 - δ) 1, ψ x = 1 - (1 - h x) / K := fun x hx => by
    simp only [hψ, c0, hc1, cutoff_of_le h2δ (show 1 - x ≤ δ by linarith [hx.1]),
      cutoff_of_ge h2δ (show 2 * δ ≤ x by linarith [hx.1])]
    ring
  obtain ⟨r0, hr0, hr0'⟩ :=
    Metric.continuousWithinAt_iff.1 (hφ.continuousOn 0 (left_mem_Icc.2 zero_le_one)) δ hδ
  obtain ⟨r1, hr1, hr1'⟩ :=
    Metric.continuousWithinAt_iff.1 (hφ.continuousOn 1 (right_mem_Icc.2 zero_le_one)) δ hδ
  refine ⟨min (1 / 4) (min (r0 / 2) (r1 / 2)), by positivity, min_le_left _ _,
    fun s hs => ?_, fun s hs => ?_⟩
  · have hη : min (1 / 4) (min (r0 / 2) (r1 / 2)) ≤ r0 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hη4 : min (1 / 4 : ℝ) (min (r0 / 2) (r1 / 2)) ≤ 1 / 4 := min_le_left _ _
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have hd' := hr0' (x := s) hsI
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
    rw [Real.dist_eq, hφ0, sub_zero] at hd'
    have hx := hv0 (φ s) ⟨(hφm hsI).1, ((abs_lt.1 hd').2).le⟩
    rw [hψφ s hsI] at hx
    field_simp at hx
    linarith
  · have hη : min (1 / 4) (min (r0 / 2) (r1 / 2)) ≤ r1 / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hη4 : min (1 / 4 : ℝ) (min (r0 / 2) (r1 / 2)) ≤ 1 / 4 := min_le_left _ _
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hd' := hr1' (x := s) hsI
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
    rw [Real.dist_eq, hφ1] at hd'
    have hx := hv1 (φ s) ⟨by linarith [(abs_lt.1 hd').1], (hφm hsI).2⟩
    rw [hψφ s hsI] at hx
    field_simp at hx
    linarith

end Knot
