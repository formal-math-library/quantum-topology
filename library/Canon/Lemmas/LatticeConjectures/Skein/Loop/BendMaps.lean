/-
The functions and the shears that bend a box into the shape of a U.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shears that bend a box

A box is bent into the shape of a U by shears of the plane.  Their profiles are a side, which
changes its sign in the middle of a row, a concave arch and an identity that is saturated away from
zero.

## Main definitions

* `LatticeConjectures.Skein.bendSide`, `LatticeConjectures.Skein.bendArch`,
  `LatticeConjectures.Skein.saturate`: the functions of the shears.

## Main results

* `LatticeConjectures.Skein.isPositiveMap_shearMid`: a shear of the middle coordinate that increases
  with it is a positive map.
-/

open Set RibbonGraphB Real Function Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-! ### The functions of the shears -/

/-- The side of a place in a bent box: `1` up to a third, `-1` from two thirds on. -/
def bendSide (y : ℝ) : ℝ :=
  1 - 2 * smoothTransition (3 * y - 1)

/-- The side is smooth. -/
theorem contDiff_bendSide : ContDiff ℝ ∞ bendSide :=
  contDiff_const.sub (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- On the left the side is `1`. -/
theorem bendSide_of_le {y : ℝ} (h : y ≤ 1 / 3) : bendSide y = 1 := by
  rw [bendSide, smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- On the right the side is `-1`. -/
theorem bendSide_of_ge {y : ℝ} (h : 2 / 3 ≤ y) : bendSide y = -1 := by
  rw [bendSide, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The side lies between `-1` and `1`. -/
theorem abs_bendSide_le (y : ℝ) : |bendSide y| ≤ 1 := by
  have h0 := smoothTransition.nonneg (3 * y - 1)
  have h1 := smoothTransition.le_one (3 * y - 1)
  rw [abs_le, bendSide]
  constructor <;> linarith

/-- There is a width so small that the side, moved by twice the width, stays monotone. -/
theorem exists_bendWidth :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 48 ∧ ∀ y, |deriv bendSide y| * (2 * ε) < 1 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    (contDiff_bendSide.continuous_deriv (by simp)).continuousOn
  refine ⟨min (1 / 48) (1 / (4 * (max B 0 + 1))), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun y => ?_⟩
  have hd : |deriv bendSide y| ≤ max B 0 := by
    rcases lt_or_ge y (1 / 4) with h | h
    · have he : bendSide =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with z hz using bendSide_of_le (by linarith [mem_Iio.1 hz])
      simp [he.deriv_eq]
    rcases le_or_gt y (3 / 4) with h' | h'
    · exact (hB y ⟨h, h'⟩).trans (le_max_left _ _)
    · have he : bendSide =ᶠ[𝓝 y] fun _ => (-1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h'] with z hz using bendSide_of_ge (by linarith [mem_Ioi.1 hz])
      simp [he.deriv_eq]
  have hm : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  calc |deriv bendSide y| * (2 * min (1 / 48) (1 / (4 * (max B 0 + 1))))
      ≤ max B 0 * (2 * (1 / (4 * (max B 0 + 1)))) := by
        exact mul_le_mul hd (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
          (by positivity) hm
    _ < 1 := by
        rw [mul_one_div, mul_div, div_lt_one (by positivity)]
        linarith

/-- The arch: a concave height with slope `1` up to a quarter and `-1` from three quarters on. -/
def bendArch (t : ℝ) : ℝ :=
  t - 1 / 6 + smoothTransition (2 * t - 1 / 2) * (1 - 2 * t)

/-- The arch is smooth. -/
theorem contDiff_bendArch : ContDiff ℝ ∞ bendArch :=
  (contDiff_id.sub contDiff_const).add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The left leg of the arch. -/
theorem bendArch_of_le {t : ℝ} (h : t ≤ 1 / 4) : bendArch t = t - 1 / 6 := by
  rw [bendArch, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- The right leg of the arch. -/
theorem bendArch_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : bendArch t = 5 / 6 - t := by
  rw [bendArch, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The arch stays under both of its legs' lines and under a third. -/
theorem bendArch_le (t : ℝ) : bendArch t ≤ 1 / 3 := by
  rw [bendArch]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · have hs := Real.smoothTransition_lt_half (x := 2 * t - 1 / 2) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hs.le (show 0 ≤ 1 - 2 * t by linarith)]
  · norm_num
  · have h1 := Real.smoothTransition_lt_half (x := 1 - (2 * t - 1 / 2)) (by linarith)
    rw [Real.smoothTransition_one_sub] at h1
    linarith [mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ smoothTransition (2 * t - 1 / 2) by linarith) (show 0 ≤ 2 * t - 1 by linarith)]

/-- The derivative of the arch. -/
theorem hasDerivAt_bendArch (t : ℝ) : HasDerivAt bendArch
    (1 - 2 * smoothTransition (2 * t - 1 / 2) +
      2 * deriv smoothTransition (2 * t - 1 / 2) * (1 - 2 * t)) t := by
  have hs := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * t - 1 / 2)).hasDerivAt.comp t (((hasDerivAt_id t).const_mul 2).sub_const (1 / 2))
  exact (((hasDerivAt_id t).sub_const (1 / 6)).add
    (hs.mul (((hasDerivAt_id t).const_mul 2).const_sub 1))).congr_deriv (by simp; ring)

/-- The arch rises before one half. -/
theorem deriv_bendArch_pos {t : ℝ} (h : t < 1 / 2) : 0 < deriv bendArch t := by
  rw [(hasDerivAt_bendArch t).deriv]
  have hd : 0 ≤ deriv smoothTransition (2 * t - 1 / 2) :=
    Monotone.deriv_nonneg smoothTransition.monotone
  have hs : smoothTransition (2 * t - 1 / 2) < 1 / 2 :=
    Real.smoothTransition_lt_half (by linarith)
  have := mul_nonneg hd (show 0 ≤ 1 - 2 * t by linarith)
  linarith

/-- The arch falls after one half. -/
theorem deriv_bendArch_neg {t : ℝ} (h : 1 / 2 < t) : deriv bendArch t < 0 := by
  rw [(hasDerivAt_bendArch t).deriv]
  have hd : 0 ≤ deriv smoothTransition (2 * t - 1 / 2) :=
    Monotone.deriv_nonneg smoothTransition.monotone
  have hs : 1 / 2 < smoothTransition (2 * t - 1 / 2) := by
    have h1 := Real.smoothTransition_lt_half (x := 1 - (2 * t - 1 / 2)) (by linarith)
    rw [Real.smoothTransition_one_sub] at h1
    linarith
  have := mul_nonneg hd (show 0 ≤ 2 * t - 1 by linarith)
  linarith

/-- The top of the arch is a nondegenerate maximum. -/
theorem iteratedDeriv_two_bendArch : iteratedDeriv 2 bendArch (1 / 2) < 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv bendArch = fun t =>
    1 - 2 * smoothTransition (2 * t - 1 / 2) +
      2 * deriv smoothTransition (2 * t - 1 / 2) * (1 - 2 * t) from
    funext fun t => (hasDerivAt_bendArch t).deriv]
  have hl : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2)
  have hs : HasDerivAt (fun t => smoothTransition (2 * t - 1 / 2))
      (deriv smoothTransition (2 * (1 / 2) - 1 / 2) * 2) (1 / 2) :=
    HasDerivAt.comp (h₂ := smoothTransition) (1 / 2 : ℝ)
      (((smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt hl
  have hs' : HasDerivAt (fun t => deriv smoothTransition (2 * t - 1 / 2))
      (deriv (deriv smoothTransition) (2 * (1 / 2) - 1 / 2) * 2) (1 / 2) :=
    HasDerivAt.comp (h₂ := deriv smoothTransition) (1 / 2 : ℝ)
      ((((contDiff_infty_iff_deriv.1 (smoothTransition.contDiff (n := ⊤))).2).differentiable
        (by simp)) _).hasDerivAt hl
  have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 1
  have h := ((hs.const_mul 2).const_sub 1).add ((hs'.const_mul 2).mul hlin)
  rw [show deriv (fun t => 1 - 2 * smoothTransition (2 * t - 1 / 2) +
    2 * deriv smoothTransition (2 * t - 1 / 2) * (1 - 2 * t)) (1 / 2 : ℝ) = _ from h.deriv]
  have := Real.smoothTransition_hasDerivAt_half.deriv
  norm_num
  linarith

/-- The slope of the saturated identity. -/
def saturateSlope (ε x : ℝ) : ℝ :=
  smoothTransition ((2 * ε - x) / ε) * smoothTransition ((2 * ε + x) / ε)

/-- The identity near zero, saturated beyond twice the width. -/
def saturate (ε x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, saturateSlope ε s

section Saturate

variable {ε : ℝ}

/-- The slope is smooth. -/
theorem contDiff_saturateSlope : ContDiff ℝ ∞ (saturateSlope ε) :=
  (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

/-- The slope lies between `0` and `1`. -/
theorem saturateSlope_mem (x : ℝ) : saturateSlope ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The derivative of the saturated identity. -/
theorem hasDerivAt_saturate (x : ℝ) : HasDerivAt (saturate ε) (saturateSlope ε x) x :=
  contDiff_saturateSlope.continuous.integral_hasStrictDerivAt 0 x |>.hasDerivAt

/-- The saturated identity is smooth. -/
theorem contDiff_saturate : ContDiff ℝ ∞ (saturate ε) :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_saturate x).differentiableAt,
    (funext fun x => (hasDerivAt_saturate x).deriv : deriv (saturate ε) = _).symm ▸
      contDiff_saturateSlope⟩

/-- The saturated identity is monotone. -/
theorem monotone_saturate : Monotone (saturate ε) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_saturate x).differentiableAt) fun x => by
    rw [(hasDerivAt_saturate x).deriv]
    exact (saturateSlope_mem x).1

/-- Within the width the saturated identity is the identity. -/
theorem saturate_of_abs_le (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ ε) : saturate ε x = x := by
  rw [saturate, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
  · simp
  · obtain ⟨h1, h2⟩ := abs_le.1 hx
    have hs' : s ∈ Icc (-ε) ε := uIcc_subset_Icc ⟨by linarith, hε.le⟩ ⟨h1, h2⟩ hs
    simp only [saturateSlope]
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith [hs'.2]),
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith [hs'.1]), one_mul]

/-- The saturated identity stays within twice the width. -/
theorem abs_saturate_le (hε : 0 < ε) (x : ℝ) : |saturate ε x| ≤ 2 * ε := by
  have key : ∀ a b : ℝ, |(∫ s in a..b, saturateSlope ε s)| ≤ |b - a| := fun a b => by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := saturateSlope ε) (C := 1) (a := a) (b := b) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (saturateSlope_mem s).1]
        exact (saturateSlope_mem s).2
  have hend : ∀ y, 2 * ε ≤ |y| → saturateSlope ε y = 0 := fun y hy => by
    rcases le_abs.1 hy with h | h
    · rw [saturateSlope, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
    · rw [saturateSlope, smoothTransition.zero_of_nonpos (x := (2 * ε + y) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]
  rcases le_or_gt |x| (2 * ε) with h | h
  · exact ((key 0 x).trans (by rw [sub_zero])).trans h
  rcases lt_abs.1 h with h' | h'
  · have hz : ∫ s in (2 * ε)..x, saturateSlope ε s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hend s ?_]
      · simp
      · rw [uIcc_of_le h'.le] at hs
        exact le_abs.2 (Or.inl hs.1)
    rw [saturate, ← intervalIntegral.integral_add_adjacent_intervals
      (contDiff_saturateSlope.continuous.intervalIntegrable 0 (2 * ε))
      (contDiff_saturateSlope.continuous.intervalIntegrable _ x), hz, add_zero]
    exact (key 0 _).trans (by rw [sub_zero, abs_of_pos (by linarith)])
  · have hz : ∫ s in (-(2 * ε))..x, saturateSlope ε s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hend s ?_]
      · simp
      · rw [uIcc_of_ge (by linarith)] at hs
        exact le_abs.2 (Or.inr (by linarith [hs.2]))
    rw [saturate, ← intervalIntegral.integral_add_adjacent_intervals
      (contDiff_saturateSlope.continuous.intervalIntegrable 0 (-(2 * ε)))
      (contDiff_saturateSlope.continuous.intervalIntegrable _ x), hz, add_zero]
    exact (key 0 _).trans (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)])

/-- Below zero the saturated identity is not below the identity. -/
theorem le_saturate_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ≤ saturate ε x := by
  have h : Monotone fun y => y - saturate ε y :=
    monotone_of_deriv_nonneg (fun y => differentiableAt_id.sub
      (hasDerivAt_saturate y).differentiableAt) fun y => by
        rw [show deriv (fun y => y - saturate ε y) y = 1 - saturateSlope ε y from
          ((hasDerivAt_id' y).sub (hasDerivAt_saturate y)).deriv]
        linarith [(saturateSlope_mem (ε := ε) y).2]
  have := h hx
  simp only [saturate, intervalIntegral.integral_same, sub_zero] at this
  simp only [saturate]
  linarith

/-- Above zero the saturated identity is not above the identity. -/
theorem saturate_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : saturate ε x ≤ x := by
  have h : Monotone fun y => y - saturate ε y :=
    monotone_of_deriv_nonneg (fun y => differentiableAt_id.sub
      (hasDerivAt_saturate y).differentiableAt) fun y => by
        rw [show deriv (fun y => y - saturate ε y) y = 1 - saturateSlope ε y from
          ((hasDerivAt_id' y).sub (hasDerivAt_saturate y)).deriv]
        linarith [(saturateSlope_mem (ε := ε) y).2]
  have := h hx
  simp only [saturate, intervalIntegral.integral_same, sub_zero] at this
  simp only [saturate]
  linarith

end Saturate

/-! ### Positive maps changing one coordinate -/

/-- A bijective shear of the middle coordinate that increases with it is a positive map. -/
theorem fderiv_shearMid {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, g p.2.1 p.2.2, p.2.2)) p w =
      (w.1, deriv (fun y => g y p.2.2) p.2.1 * w.2.1 + deriv (g p.2.1) p.2.2 * w.2.2, w.2.2) := by
  have hd := hg.differentiable (by simp) p.2
  have h1 := hd.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, g p.2.1 p.2.2, p.2.2)) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk
      (h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).snd)
  rw [hf.fderiv]
  have e1 : deriv (fun y => g y p.2.2) p.2.1 =
      fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p.2 (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => g q.1 q.2) p.2.1
      (hd.hasFDerivAt : HasFDerivAt _ _ (p.2.1, p.2.2))
      ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))).deriv
  have e2 : deriv (g p.2.1) p.2.2 = fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p.2 (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => g q.1 q.2) p.2.2
      (hd.hasFDerivAt : HasFDerivAt _ _ (p.2.1, p.2.2))
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2))).deriv
  have hw : w.2 = w.2.1 • ((1, 0) : ℝ × ℝ) + w.2.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq, true_and, and_true]
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, e1, e2]
  ring

/-- Positive maps compose. -/
theorem IsPositiveMap.comp_univ {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : IsPositiveMap g univ)
    (hf : IsPositiveMap f univ) : IsPositiveMap (g ∘ f) univ where
  contDiffOn := hg.contDiffOn.comp hf.contDiffOn fun _ _ => mem_univ _
  injOn p _ q _ h :=
    hf.injOn (mem_univ _) (mem_univ _) (hg.injOn (mem_univ _) (mem_univ _) h)
  det_pos p _ := by
    rw [fderiv_comp p (((contDiffOn_univ.1 hg.contDiffOn).differentiable (by simp)) _)
      (((contDiffOn_univ.1 hf.contDiffOn).differentiable (by simp)) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos (hg.det_pos _ (mem_univ _)) (hf.det_pos p (mem_univ _))

/-- A shear of the middle coordinate that increases with it is a positive map. -/
theorem isPositiveMap_shearMid {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (hpos : ∀ y h, 0 < deriv (fun y => g y h) y) :
    IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, g p.2.1 p.2.2, p.2.2)) univ where
  contDiffOn := (contDiff_fst.prodMk ((hg.comp contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_snd))).contDiffOn
  injOn p _ q _ h := by
    obtain ⟨d, y, z⟩ := p
    obtain ⟨d', y', z'⟩ := q
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    obtain rfl := (strictMono_of_deriv_pos fun y => hpos y z).injective h
    rfl
  det_pos p _ := by
    simp only [fderiv_shearMid hg, det3]
    simpa using hpos p.2.1 p.2.2

end LatticeConjectures.Skein

end
