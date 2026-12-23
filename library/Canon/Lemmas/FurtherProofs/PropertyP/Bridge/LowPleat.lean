/-
The path from the second to the third pleated surface over a torus with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FoldedPleat
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinHole

/-!
# The folds of a pleated surface are lowered

Zero stays a regular value when the folds of a pleated surface are taken away off the middle.

## Main results

* `FurtherProofs.PropertyP.IsRimmed.fderiv_level_ne_zero`: the path from the second pleated
  surface to the third one.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {c : ℂ → ℝ} {u : ℝ} {q : ℂ × ℝ} {z : ℂ}

/-! ### The mirror image -/

private theorem swap_mem (hz : z ∈ markedPlane) : (⟨z.im, z.re⟩ : ℂ) ∈ markedPlane :=
  ⟨fun m n => (hz.1 n m).symm, fun m n =>
    ⟨fun h => (hz.2 n m).2 (Complex.ext (congrArg Complex.im h) (congrArg Complex.re h)),
      fun h => (hz.2 n m).1 (Complex.ext (congrArg Complex.im h) (congrArg Complex.re h))⟩⟩

private theorem saddleLevel_swap (z : ℂ) : saddleLevel ⟨z.im, z.re⟩ = -saddleLevel z := by
  rw [saddleLevel, saddleLevel]
  ring

private theorem saddleDist_swap (z : ℂ) : saddleDist ⟨z.im, z.re⟩ = saddleDist z := by
  rw [saddleDist, saddleDist]
  ring

private theorem contDiff_swap : ContDiff ℝ ∞ fun z : ℂ => (⟨z.im, z.re⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (Complex.imCLM.contDiff.prodMk Complex.reCLM.contDiff)

/-- The two coordinates are exchanged. -/
theorem IsRimmed.mirror (hc : IsRimmed c) : IsRimmed fun z => -c ⟨z.im, z.re⟩ where
  contDiffOn := (hc.contDiffOn.comp contDiff_swap.contDiffOn fun _ hz => swap_mem hz).neg
  add_eq m n hz := congrArg Neg.neg (hc.add_eq n m (swap_mem hz))
  eq_right hz h := by
    rw [hc.eq_left (swap_mem hz) (by rw [saddleLevel_swap]; exact neg_lt_neg h), saddleLevel_swap,
      neg_neg, neg_neg]
  eq_left hz h := by
    rw [hc.eq_right (swap_mem hz) (by rw [saddleLevel_swap]; exact lt_neg.1 h), saddleLevel_swap]
  abs_lt hz h := by
    rw [abs_neg]
    exact hc.abs_lt (swap_mem hz) (by rwa [saddleLevel_swap, abs_neg])

/-! ### The level in the middle -/

private theorem mixedLevel_eq_of_le (hr : saddleDist z ≤ 33 / 20) (h : |saddleLevel z| ≤ 64 / 65) :
    mixedLevel c z = saddleLevel z := by
  have h1 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  rw [mixedLevel, rimBump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, add_sub_cancel]

/-- In the middle the mixed level is a growing function of the level. -/
theorem IsRimmed.exists_hasDerivAt_mixedLevel (hc : IsRimmed c) (hz : z ∈ markedPlane)
    (hr : saddleDist z ≤ 31 / 20) : ∃ φ : ℝ → ℝ, ∃ a > 0, HasDerivAt φ a (saddleLevel z) ∧
      ∀ᶠ w in 𝓝 z, mixedLevel c w = φ (saddleLevel w) := by
  rcases le_or_gt |saddleLevel z| (63 / 64) with h | h
  · refine ⟨id, 1, one_pos, hasDerivAt_id _, ?_⟩
    filter_upwards [contDiff_saddleDist.continuous.continuousAt.eventually_lt_const
      (hr.trans_lt (by norm_num : (31 / 20 : ℝ) < 33 / 20)),
      contDiff_saddleLevel.continuous.continuousAt.abs.eventually_lt_const
        (h.trans_lt (by norm_num : (63 / 64 : ℝ) < 64 / 65))] with w hw hw1
    exact mixedLevel_eq_of_le hw.le hw1.le
  · simpa using hc.exists_hasDerivAt_level ⟨zero_le_one, le_rfl⟩ hz h

/-- In the middle the mixed level has the sign of the level. -/
theorem IsRimmed.mixedLevel_eq_or (hc : IsRimmed c) (hz : z ∈ markedPlane)
    (hr : saddleDist z ≤ 31 / 20) :
    mixedLevel c z = saddleLevel z ∨ 0 < saddleLevel z * mixedLevel c z := by
  rcases le_or_gt |saddleLevel z| (63 / 64) with h | h
  · exact .inl (mixedLevel_eq_of_le (by linarith) (by linarith))
  · have h1 : 0 < saddleLevel z * c z := by
      rcases lt_abs.1 h with h1 | h1
      · rw [hc.eq_right hz h1]
        exact mul_pos (by linarith) (rimAngle_pos _)
      · rw [hc.eq_left hz (lt_neg.1 h1)]
        exact mul_pos_of_neg_of_neg (by linarith) (neg_neg_of_pos (rimAngle_pos _))
    have h2 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem h1
      (mul_self_pos.2 fun h2 : saddleLevel z = 0 => by norm_num [h2] at h)
      ⟨rimBump_nonneg 34 200 2 z, rimBump_le_one ..⟩
    refine .inr (lt_of_lt_of_eq h2 ?_)
    rw [mixedLevel, smul_eq_mul]
    ring

/-- The level at a fold. -/
theorem IsRimmed.lt_of_mixedLevel_le (hc : IsRimmed c) (hz : z ∈ markedPlane)
    (h0 : 0 ≤ saddleLevel z) (h : mixedLevel c z ≤ π - 7 / 10) :
    1 < 1500 * (1 - saddleLevel z ^ 2) := by
  by_contra! h1
  have h2 : 63 / 64 < saddleLevel z := by nlinarith
  have h3 : √(1 - saddleLevel z) < 7 / 320 := (sqrt_lt' (by norm_num)).2 (by nlinarith)
  rw [mixedLevel, rimBump_eq_zero (.inr (by linarith)), zero_mul, add_zero, hc.eq_right hz h2,
    rimAngle] at h
  rcases (sqrt_nonneg (1 - saddleLevel z)).eq_or_lt with h4 | h4
  · rw [← h4, mul_zero, arctan_zero] at h
    linarith
  · have h5 := lt_tan (arctan_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 16) h4))
      (arctan_lt_pi_div_two _)
    rw [tan_arctan] at h5
    linarith

/-! ### The fold for fixed coordinates -/

/-- **The value of a fold** at a time where its derivative vanishes. -/
theorem fold_mem_of_eq_zero {m d t : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : 1 - deriv quickAngle t + m * (10 / 3 * ((3 * (10 / 3 * t) ^ 2 - 1) / 1600 + d) -
      (1 - deriv quickAngle t)) = 0) :
    t < 1 ∧ t - quickAngle t + m * (10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 + d) -
        (t - quickAngle t)) ∈ Icc (-(π - 7 / 10)) 0 ∧
      (t - quickAngle t + m * (10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 + d) -
        (t - quickAngle t)) = 0 → d ≠ 0) := by
  have ht1 : t < 1 := by
    by_contra! h1
    obtain ⟨a, ha, -, h2⟩ := exists_lt_deriv_quickAngle
    have h3 := h2 t (ha.2.trans_le (h1.trans (le_abs_self t)))
    exact ((convex_Ioi (0 : ℝ)).add_smul_sub_mem (sub_pos.2 h3)
      (show 0 < 10 / 3 * ((3 * (10 / 3 * t) ^ 2 - 1) / 1600 + d) by nlinarith) hm).ne' h
  refine ⟨ht1, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [quickAngle_zero]
    refine ⟨⟨?_, ?_⟩, fun _ hd => ?_⟩
    · norm_num
      linarith [pi_gt_three]
    · norm_num
    · subst hd
      exact ((convex_Iio (0 : ℝ)).add_smul_sub_mem
        (show 1 - deriv quickAngle 0 < 0 by linarith [three_lt_deriv_quickAngle])
        (show 10 / 3 * ((3 * (10 / 3 * 0) ^ 2 - 1) / 1600 + 0) < (0 : ℝ) by norm_num) hm).ne h
  · have h1 : t - quickAngle t + m * (10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 + d) -
        (t - quickAngle t)) < 0 := by
      rcases hm.1.eq_or_lt with rfl | h1
      · rw [zero_mul, add_zero]
        exact sub_neg.2 (lt_quickAngle ⟨ht, ht1.le⟩)
      · have h2 := mul_nonneg (sub_nonneg.2 hm.2) (sub_nonneg.2 (mul_deriv_quickAngle_le ht.le))
        have h3 := mul_pos h1 (pow_pos (show 0 < 10 / 3 * t by linarith) 3)
        linear_combination t * h + h2 + h3 / 800
    refine ⟨⟨(convex_Ici (-(π - 7 / 10))).add_smul_sub_mem (mem_Ici.2 ?_) (mem_Ici.2 ?_) hm, h1.le⟩,
      fun h2 => absurd h2 h1.ne⟩
    · rcases le_total t (7 / 10) with h2 | h2
      · obtain ⟨k, hk, h3⟩ := exists_quickAngle_eq_mul
        have h4 := le_of_abs_le (abs_quickAngle_le (7 / 10))
        rw [h3 _ (by norm_num [abs_of_pos])] at h4
        rw [h3 t (by rwa [abs_of_pos ht])]
        nlinarith [hk.1]
      · linarith [le_of_abs_le (abs_quickAngle_le t)]
    · have h2 := pow_pos ht 3
      have h3 := mul_nonneg ht.le hd
      nlinarith [pi_gt_three]

/-- **The fold for a fixed time** grows with the distance from the saddle for small distances, and
then it falls. -/
theorem exists_hasDerivAt_fold (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (r : ℝ) : ∃ b, HasDerivAt (fun r => t - quickAngle t + u * smoothTransition (31 - 20 * r) *
        (10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 +
          (r + smoothTransition (4 * r - 2) * (1 - r))) - (t - quickAngle t))) b r ∧
      (r ≤ 3 / 4 → 0 ≤ b) ∧ (3 / 4 ≤ r → b ≤ 0) ∧ (3 / 4 ≤ r → r ≤ 1 → b = 0) := by
  have hσ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have h1 := (hσ (31 - 20 * r)).hasDerivAt.comp r (((hasDerivAt_id r).const_mul 20).const_sub 31)
  have h2 := (hσ (4 * r - 2)).hasDerivAt.comp r (((hasDerivAt_id r).const_mul 4).sub_const 2)
  have h3 := (h1.const_mul u).mul (((((hasDerivAt_id r).add
    (h2.mul ((hasDerivAt_id r).const_sub 1))).const_add
      (((10 / 3 * t) ^ 2 - 1) / 1600)).const_mul (10 / 3 * t)).sub_const (t - quickAngle t))
  refine ⟨u * (smoothTransition (31 - 20 * r) * (10 / 3 * t * (1 - smoothTransition (4 * r - 2) +
      4 * (deriv smoothTransition (4 * r - 2) * (1 - r)))) -
    20 * (deriv smoothTransition (31 - 20 * r) * (10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 +
      (r + smoothTransition (4 * r - 2) * (1 - r))) - (t - quickAngle t)))),
    (h3.const_add (t - quickAngle t)).congr_deriv ?_, fun hr => ?_, fun hr => ?_, fun hr hr1 => ?_⟩
  · simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    ring
  · rw [deriv_smoothTransition_eq_zero (.inr (by linarith : 1 ≤ 31 - 20 * r)), zero_mul, mul_zero,
      sub_zero]
    have h4 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := 4 * r - 2))
      (by linarith : 0 ≤ 1 - r)
    have h5 := smoothTransition.le_one (4 * r - 2)
    exact mul_nonneg hu.1 (mul_nonneg (smoothTransition.nonneg _) (mul_nonneg (by linarith)
      (by linarith)))
  · rw [deriv_smoothTransition_eq_zero (.inr (by linarith : 1 ≤ 4 * r - 2)),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * r - 2)]
    have h4 : t ≤ quickAngle t := by
      rcases ht.eq_or_lt with rfl | h4
      · exact quickAngle_zero.ge
      · exact (lt_quickAngle ⟨h4, ht1.le⟩).le
    have h5 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := 31 - 20 * r))
      (show 0 ≤ 10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 + (r + 1 * (1 - r))) -
        (t - quickAngle t) by nlinarith [pow_nonneg ht 3])
    have h6 := mul_nonneg hu.1 h5
    linear_combination 20 * h6
  · rw [deriv_smoothTransition_eq_zero (.inr (by linarith : 1 ≤ 4 * r - 2)),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * r - 2),
      deriv_smoothTransition_eq_zero (.inr (by linarith : 1 ≤ 31 - 20 * r))]
    ring

/-- A critical zero would be at a negative time. -/
private theorem IsRimmed.neg_of_hasFDerivAt (hc : IsRimmed c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q.1 ∈ markedPlane) (hr : saddleDist q.1 ≤ 31 / 20)
    (h0 : (1 - u) * levelPleat c q + u * lowPleat c q = 0)
    (h : HasFDerivAt (fun q => (1 - u) * levelPleat c q + u * lowPleat c q)
      (0 : ℂ × ℝ →L[ℝ] ℝ) q) : q.2 < 0 := by
  by_contra! ht
  obtain ⟨z, t⟩ := q
  change z ∈ markedPlane at hq
  change saddleDist z ≤ 31 / 20 at hr
  change 0 ≤ t at ht
  have hF : ∀ p, (1 - u) * levelPleat c p + u * lowPleat c p = mixedLevel c p.1 +
      (p.2 - quickAngle p.2 + u * rimBump 31 3000 1 p.1 * (10 / 3 * p.2 *
        (((10 / 3 * p.2) ^ 2 - 1) / 1600 + (saddleDist p.1 +
          smoothTransition (4 * saddleDist p.1 - 2) * (1 - saddleDist p.1))) -
        (p.2 - quickAngle p.2))) := fun p => by
    rw [lowPleat, levelPleat, lowFold]
    ring
  obtain ⟨h2, h3⟩ := hasFDerivAt_zero_prod h
  simp only [hF] at h0 h2 h3
  set d := saddleDist z + smoothTransition (4 * saddleDist z - 2) * (1 - saddleDist z) with hd
  have hd0 : 0 ≤ d := by
    nlinarith [saddleDist_nonneg z, smoothTransition.nonneg (4 * saddleDist z - 2),
      smoothTransition.le_one (4 * saddleDist z - 2)]
  have k1 := (hasDerivAt_id' t).sub (contDiff_quickAngle.differentiable (by simp) t).hasDerivAt
  have k2 := (((hasDerivAt_id' t).const_mul (10 / 3)).mul ((((((hasDerivAt_id' t).const_mul
    (10 / 3)).pow 2).sub_const 1).div_const 1600).add_const d)).congr_deriv
      (show _ = 10 / 3 * ((3 * (10 / 3 * t) ^ 2 - 1) / 1600 + d) by simp; ring)
  obtain ⟨ht1, ⟨h4, h5⟩, h6⟩ := fold_mem_of_eq_zero
    ⟨mul_nonneg hu.1 (rimBump_nonneg 31 3000 1 z),
      mul_le_one₀ hu.2 (rimBump_nonneg ..) (rimBump_le_one ..)⟩ hd0 ht
    (((k1.add ((k2.sub k1).const_mul (u * rimBump 31 3000 1 z))).const_add
      (mixedLevel c z)).unique h3)
  -- the level is positive, or the point is on the fold
  have h7 : 0 ≤ saddleLevel z ∧ (saddleLevel z = 0 → d ≠ 0) := by
    rcases hc.mixedLevel_eq_or hq hr with h7 | h7
    · exact ⟨by linarith, fun h8 => h6 (by linarith)⟩
    · have h8 := pos_of_mul_pos_left h7 (by linarith)
      exact ⟨h8.le, fun h9 => absurd h9 h8.ne'⟩
  have h8 := hc.lt_of_mixedLevel_le hq h7.1 (by linarith)
  obtain ⟨φ, a, ha, hφ, h9⟩ := hc.exists_hasDerivAt_mixedLevel hq hr
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := exists_hasDerivAt_fold hu ht ht1 (saddleDist z)
  have h10 : ∀ᶠ w in 𝓝 z, 1 < 1500 * (1 - saddleLevel w ^ 2) :=
    (continuous_const.mul (continuous_const.sub
      (contDiff_saddleLevel.continuous.pow 2))).continuousAt.eventually_const_lt h8
  obtain ⟨h11, h12⟩ := sin_eq_zero_of_hasFDerivAt h2 hφ hb (by
    filter_upwards [h9, h10] with w hw hw1
    rw [hw, rimBump, smoothTransition.one_of_one_le (x := 3000 * _ - 1) (by linarith), mul_one])
  have hx := cos_le_one (2 * π * z.re)
  have hx1 := neg_one_le_cos (2 * π * z.re)
  have hy := cos_le_one (2 * π * z.im)
  have hy1 := neg_one_le_cos (2 * π * z.im)
  have hs : saddleLevel z = (cos (2 * π * z.re) - cos (2 * π * z.im)) / 2 := rfl
  have hϱ : saddleDist z = (2 + cos (2 * π * z.re) + cos (2 * π * z.im)) / 2 := rfl
  rcases le_total (saddleDist z) (3 / 4) with h13 | h13
  · rcases cos_eq_or_of_sin_eq_zero ((mul_eq_zero.1 h11).resolve_left
      (by linarith [hb1 h13])) with e | e
    · linarith
    · have h14 : saddleDist z = 0 := by linarith [h7.1]
      refine h7.2 (by linarith [h7.1]) ?_
      rw [hd, h14, smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
  · rcases cos_eq_or_of_sin_eq_zero ((mul_eq_zero.1 h12).resolve_left
      (by linarith [hb2 h13])) with e | e
    · linarith [h7.1]
    · rw [hb3 h13 (by linarith), add_zero] at h11
      rcases cos_eq_or_of_sin_eq_zero ((mul_eq_zero.1 h11).resolve_left ha.ne') with e1 | e1
      · rw [hs, e, e1] at h8
        norm_num at h8
      · linarith

/-- **The path from the second to the third pleated surface.** -/
theorem IsRimmed.fderiv_level_ne_zero (hc : IsRimmed c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q.1 ∈ markedPlane) (h0 : (1 - u) * levelPleat c q + u * lowPleat c q = 0) :
    fderiv ℝ (fun q => (1 - u) * levelPleat c q + u * lowPleat c q) q ≠ 0 := by
  intro h
  have h1 : HasFDerivAt (fun q => (1 - u) * levelPleat c q + u * lowPleat c q)
      (0 : ℂ × ℝ →L[ℝ] ℝ) q := by
    rw [← h]
    refine (((hc.contDiffOn_levelPleat.contDiffAt ?_).differentiableAt (by simp)).const_mul _
      |>.add (((hc.contDiffOn_lowPleat.contDiffAt ?_).differentiableAt
        (by simp)).const_mul _)).hasFDerivAt <;>
    exact (isOpen_markedPlane.preimage continuous_fst).mem_nhds hq
  rcases le_or_gt (saddleDist q.1) (31 / 20) with hr | hr
  · -- one of the time and the time of the mirror image is not negative
    have h2 := hc.neg_of_hasFDerivAt hu hq hr h0 h1
    have h3 : ∀ p : ℂ × ℝ, (1 - u) * levelPleat (fun z => -c ⟨z.im, z.re⟩) p +
        u * lowPleat (fun z => -c ⟨z.im, z.re⟩) p =
          -((1 - u) * levelPleat c (⟨p.1.im, p.1.re⟩, -p.2) +
            u * lowPleat c (⟨p.1.im, p.1.re⟩, -p.2)) := fun p => by
      simp only [lowPleat, levelPleat, mixedLevel, rimBump, lowFold, saddleLevel_swap,
        saddleDist_swap, quickAngle_neg, neg_sq]
      ring
    have h4 : Differentiable ℝ fun p : ℂ × ℝ => ((⟨p.1.im, p.1.re⟩, -p.2) : ℂ × ℝ) :=
      ((contDiff_swap.comp contDiff_fst).prodMk contDiff_snd.neg).differentiable (by simp)
    have h5 := hc.mirror.neg_of_hasFDerivAt (q := (⟨q.1.im, q.1.re⟩, -q.2)) hu (swap_mem hq)
      (by rwa [saddleDist_swap]) (by rw [h3, neg_neg]; exact neg_eq_zero.2 h0) (by
        simp only [h3]
        exact (HasFDerivAt.comp (f := fun p : ℂ × ℝ => ((⟨p.1.im, p.1.re⟩, -p.2) : ℂ × ℝ))
          (⟨q.1.im, q.1.re⟩, -q.2) (g := fun q => (1 - u) * levelPleat c q + u * lowPleat c q)
            (g' := 0) (by rwa [neg_neg]) (h4 _).hasFDerivAt).neg.congr_fderiv (by simp))
    exact (neg_neg_iff_pos.1 h5).not_gt h2
  · -- the two functions agree near the point
    have h2 : ∀ p : ℂ × ℝ, 31 / 20 < saddleDist p.1 → lowPleat c p = levelPleat c p :=
      fun p hp => by rw [lowPleat, rimBump_eq_zero (.inl (by linarith)), zero_mul, add_zero]
    refine hc.fderiv_folded_ne_zero ⟨zero_le_one, le_rfl⟩ hq (by
      rw [h2 q hr] at h0
      linear_combination h0)
      ((EventuallyEq.fderiv_eq ?_).trans h)
    filter_upwards [(contDiff_saddleDist.continuous.comp
      continuous_fst).continuousAt.eventually_const_lt hr] with p hp
    rw [h2 p hp]
    ring

end FurtherProofs.PropertyP
