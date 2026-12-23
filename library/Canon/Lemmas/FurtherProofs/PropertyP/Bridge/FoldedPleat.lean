/-
The path from the first to the second pleated surface over a torus with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PleatSigns

/-!
# The level of a pleated surface

A function of the level and of the distance from the saddle has few critical points.  Therefore zero
stays a regular value when the level of a pleated surface is changed.

## Main results

* `FurtherProofs.PropertyP.sin_eq_zero_of_hasFDerivAt`: critical points of functions of the level
  and of the distance.
* `FurtherProofs.PropertyP.IsRimmed.fderiv_folded_ne_zero`: the path from the first pleated
  surface to the second one.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The smooth transition is constant off the interval `(0, 1)`. -/
theorem deriv_smoothTransition_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) :
    deriv smoothTransition x = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun y => by
      rw [smoothTransition.zero_of_nonpos h]
      exact smoothTransition.nonneg y)
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun y => by
      rw [smoothTransition.one_of_one_le h]
      exact smoothTransition.le_one y)

section Saddle

variable {z : ℂ}

private theorem hasDerivAt_cos_add (x : ℝ) :
    HasDerivAt (fun r => cos (2 * π * (x + r))) (-(2 * π * sin (2 * π * x))) 0 := by
  refine (((hasDerivAt_id (0 : ℝ)).const_add x).const_mul (2 * π)).cos.congr_deriv ?_
  simp only [id, add_zero]
  ring

/-- **Critical points of functions of the level and of the distance.** -/
theorem sin_eq_zero_of_hasFDerivAt {f : ℂ → ℝ} {φ γ : ℝ → ℝ} {a b : ℝ}
    (h : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z) (hφ : HasDerivAt φ a (saddleLevel z))
    (hγ : HasDerivAt γ b (saddleDist z))
    (hf : ∀ᶠ w in 𝓝 z, f w = φ (saddleLevel w) + γ (saddleDist w)) :
    (a + b) * sin (2 * π * z.re) = 0 ∧ (a - b) * sin (2 * π * z.im) = 0 := by
  have h1 := h.congr_of_eventuallyEq (hf.mono fun _ h => h.symm)
  have key {δ : ℝ → ℂ} {v : ℂ} {A B : ℝ} (h4 : δ 0 = z) (h5 : HasDerivAt δ v 0)
      (hA : HasDerivAt (fun r => saddleLevel (δ r)) A 0)
      (hB : HasDerivAt (fun r => saddleDist (δ r)) B 0) : a * A + b * B = 0 :=
    ((hφ.comp_of_eq (0 : ℝ) hA (by rw [h4])).add (hγ.comp_of_eq (0 : ℝ) hB (by rw [h4]))).unique
      (h1.comp_hasDerivAt_of_eq (0 : ℝ) h5 h4.symm)
  have k1 := hasDerivAt_cos_add z.re
  have k2 := hasDerivAt_cos_add z.im
  constructor
  · have e1 := key (δ := fun r => z + r) (by simp) (Complex.ofRealCLM.hasDerivAt.const_add z)
      (((k1.sub_const (cos (2 * π * z.im))).div_const 2).congr_of_eventuallyEq
        (.of_forall fun r => by simp [saddleLevel]))
      ((((k1.const_add 2).add_const (cos (2 * π * z.im))).div_const 2).congr_of_eventuallyEq
        (.of_forall fun r => by simp [saddleDist]))
    exact (mul_eq_zero.1 (show π * ((a + b) * sin (2 * π * z.re)) = 0 by
      linear_combination -e1)).resolve_left pi_ne_zero
  · have e1 := key (δ := fun r => z + r * Complex.I) (by simp)
      ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add z)
      (((k2.const_sub (cos (2 * π * z.re))).div_const 2).congr_of_eventuallyEq
        (.of_forall fun r => by simp [saddleLevel]))
      (((k2.const_add (2 + cos (2 * π * z.re))).div_const 2).congr_of_eventuallyEq
        (.of_forall fun r => by simp [saddleDist]))
    exact (mul_eq_zero.1 (show π * ((a - b) * sin (2 * π * z.im)) = 0 by
      linear_combination e1)).resolve_left pi_ne_zero

/-- A critical point is critical in the plane and in the time. -/
theorem hasFDerivAt_zero_prod {F : ℂ × ℝ → ℝ} {q : ℂ × ℝ}
    (h : HasFDerivAt F (0 : ℂ × ℝ →L[ℝ] ℝ) q) :
    HasFDerivAt (fun z => F (z, q.2)) (0 : ℂ →L[ℝ] ℝ) q.1 ∧
      HasDerivAt (fun t => F (q.1, t)) 0 q.2 :=
  ⟨(h.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).congr_fderiv
      (ContinuousLinearMap.zero_comp _),
    (h.comp_hasDerivAt_of_eq q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
      rfl).congr_deriv rfl⟩

theorem cos_eq_or_of_sin_eq_zero {x : ℝ} (h : sin x = 0) : cos x = 1 ∨ cos x = -1 := by
  have h1 := sin_sq_add_cos_sq x
  rw [h, zero_pow two_ne_zero, zero_add, sq] at h1
  exact mul_self_eq_one_iff.1 h1

/-- The level is between `-1` and `1` off the two marked points. -/
theorem abs_saddleLevel_lt (hz : z ∈ markedPlane) : |saddleLevel z| < 1 := by
  have h1 := cos_le_one (2 * π * z.re)
  have h2 := neg_one_le_cos (2 * π * z.re)
  have h3 := cos_le_one (2 * π * z.im)
  have h4 := neg_one_le_cos (2 * π * z.im)
  have key : ∀ {x y : ℝ}, cos (2 * π * x) = 1 → cos (2 * π * y) = -1 →
      ∃ m n : ℤ, x = m ∧ y = n + 1 / 2 := fun {x y} hx hy => by
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 hx
    obtain ⟨n, hn⟩ := cos_eq_neg_one_iff.1 hy
    exact ⟨m, n, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination -hm),
      mul_left_cancel₀ two_pi_pos.ne' (by linear_combination -hn)⟩
  rw [abs_lt, saddleLevel]
  constructor
  · by_contra h
    obtain ⟨m, n, hm, hn⟩ := key (x := z.im) (y := z.re) (by linarith) (by linarith)
    exact (hz.2 n m).1 (Complex.ext hn hm)
  · by_contra h
    obtain ⟨m, n, hm, hn⟩ := key (x := z.re) (y := z.im) (by linarith) (by linarith)
    exact (hz.2 m n).2 (Complex.ext hm hn)

end Saddle

section Rim

variable {s u : ℝ}

theorem rimAngle_pos (s : ℝ) : 0 < rimAngle s := by
  unfold rimAngle
  linarith [arctan_lt_pi_div_two (16 * √(1 - s))]

private theorem exists_hasDerivAt_rimAngle (h : s < 1) : ∃ d > 0, HasDerivAt rimAngle d s := by
  have h1 : 0 < 1 - s := sub_pos.2 h
  have h3 : 0 < √(1 - s) := sqrt_pos.2 h1
  exact ⟨_, neg_pos.2 (mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num)
      (mul_pos two_pos h3))))), ((((hasDerivAt_id s).const_sub 1).sqrt h1.ne').const_mul
        16).arctan.const_mul 2 |>.const_sub π⟩

/-- Next to the marked points the angle is more than `1`. -/
private theorem one_lt_rimAngle (h : 63 / 64 < s) (h1 : 200 * (1 - s ^ 2) ≤ 3) :
    1 < rimAngle s := by
  have h2 : √(1 - s) < 1 / 10 := (sqrt_lt' (by norm_num)).2 (by nlinarith)
  have h3 : arctan (16 * √(1 - s)) < π / 2 - 1 / 2 := by
    have h6 : 0 < sin (1 / 2) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
    rw [← arctan_tan (x := π / 2 - 1 / 2) (by linarith [pi_gt_three]) (by norm_num),
      arctan_lt_arctan_iff, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, lt_div_iff₀ h6]
    have h4 := one_sub_sq_div_two_le_cos (x := 1 / 2)
    have h5 := sin_lt (show (0 : ℝ) < 1 / 2 by norm_num)
    nlinarith [sqrt_nonneg (1 - s)]
  unfold rimAngle
  linarith

/-- The angle next to a marked point, mixed with the level. -/
def rimLevel (u s : ℝ) : ℝ :=
  rimAngle s + u * smoothTransition (200 * (1 - s ^ 2) - 2) * (s - rimAngle s)

/-- **The mixed level grows** next to the marked points. -/
theorem exists_hasDerivAt_rimLevel (hu : u ∈ Icc (0 : ℝ) 1) (h : 63 / 64 < s) (h1 : s < 1) :
    ∃ d > 0, HasDerivAt (rimLevel u) d s := by
  obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_rimAngle h1
  have h3 : HasDerivAt (fun s : ℝ => smoothTransition (200 * (1 - s ^ 2) - 2))
      (deriv smoothTransition (200 * (1 - s ^ 2) - 2) * (-(400 * s))) s := by
    refine ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s ?_
    refine ((((hasDerivAt_pow 2 s).const_sub 1).const_mul 200).sub_const 2).congr_deriv ?_
    norm_num
    ring
  refine ⟨_, ?_, h2.add ((h3.const_mul u).mul ((hasDerivAt_id s).sub h2))⟩
  set B := smoothTransition (200 * (1 - s ^ 2) - 2)
  have h4 : 0 ≤ B ∧ B ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h5 : 0 ≤ deriv smoothTransition (200 * (1 - s ^ 2) - 2) * (rimAngle s - s) := by
    rcases le_or_gt 1 (200 * (1 - s ^ 2) - 2) with h5 | h5
    · rw [deriv_smoothTransition_eq_zero (.inr h5), zero_mul]
    · exact mul_nonneg smoothTransition.monotone.deriv_nonneg
        (by linarith [one_lt_rimAngle h (by linarith)])
  have h6 : 0 ≤ u * B ∧ u * B ≤ 1 := ⟨mul_nonneg hu.1 h4.1, mul_le_one₀ hu.2 h4.1 h4.2⟩
  have h7 : 0 < (1 - u * B) * d + u * B := by
    rcases h6.2.eq_or_lt with h7 | h7
    · rw [h7]
      norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h7) hd) h6.1
  have h8 := mul_nonneg (mul_nonneg hu.1 (show 0 ≤ 400 * s by linarith)) h5
  show 0 < d + (u * (_ * -(400 * s)) * (s - rimAngle s) + u * B * (1 - d))
  nlinarith

end Rim

variable {c : ℂ → ℝ} {u : ℝ} {q : ℂ × ℝ} {z : ℂ}

/-- **Next to the marked points** the mixed level is a growing function of the level. -/
theorem IsRimmed.exists_hasDerivAt_level (hc : IsRimmed c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ markedPlane) (h : 63 / 64 < |saddleLevel z|) :
    ∃ φ : ℝ → ℝ, ∃ a > 0, HasDerivAt φ a (saddleLevel z) ∧
      ∀ᶠ w in 𝓝 z, (1 - u) * c w + u * mixedLevel c w = φ (saddleLevel w) := by
  have hd : ∀ w, saddleDist w ≤ 2 - |saddleLevel w| := fun w => by
    rw [le_sub_comm, abs_le, saddleLevel, saddleDist]
    constructor <;> linarith [cos_le_one (2 * π * w.re), cos_le_one (2 * π * w.im)]
  have hb : ∀ w, 63 / 64 < |saddleLevel w| →
      rimBump 34 200 2 w = smoothTransition (200 * (1 - saddleLevel w ^ 2) - 2) := fun w hw => by
    rw [rimBump, smoothTransition.one_of_one_le (by linarith [hd w]), one_mul]
  have hs := contDiff_saddleLevel.continuous.continuousAt (x := z)
  have hn := (hs.abs.eventually_const_lt h).and (isOpen_markedPlane.mem_nhds hz)
  have h1 := abs_saddleLevel_lt hz
  rcases lt_abs.1 h with h2 | h2
  · obtain ⟨a, ha, h3⟩ := exists_hasDerivAt_rimLevel hu h2 (lt_of_abs_lt h1)
    refine ⟨_, a, ha, h3, ?_⟩
    filter_upwards [hn, hs.eventually_const_lt h2] with w hw hw2
    rw [mixedLevel, hb w hw.1, hc.eq_right hw.2 hw2, rimLevel]
    ring
  · obtain ⟨a, ha, h3⟩ := exists_hasDerivAt_rimLevel hu h2 (neg_lt.1 (neg_lt_of_abs_lt h1))
    refine ⟨fun s => -rimLevel u (-s), a, ha, ?_, ?_⟩
    · exact ((h3.comp (saddleLevel z) (hasDerivAt_neg _)).neg).congr_deriv (by ring)
    · filter_upwards [hn, hs.eventually_lt_const (lt_neg.1 h2)] with w hw hw2
      rw [mixedLevel, hb w hw.1, hc.eq_left hw.2 hw2, rimLevel, neg_sq]
      ring

/-- **The folds are large.** -/
theorem lt_abs_sub_quickAngle {t : ℝ} (h : deriv quickAngle t = 1) :
    7 / 5 < |t - quickAngle t| := by
  obtain ⟨a, ha, h1, h2⟩ := exists_lt_deriv_quickAngle
  have hta : |t| = a := le_antisymm (not_lt.1 fun h3 => (h2 t h3).ne h)
    (not_lt.1 fun h3 => (h1 t h3).ne' h)
  have hd : Differentiable ℝ quickAngle := contDiff_quickAngle.differentiable (by simp)
  have hg : ∀ x, HasDerivAt (fun x => quickAngle x - x) (deriv quickAngle x - 1) x := fun x =>
    (hd x).hasDerivAt.sub (hasDerivAt_id x)
  have hgc : Continuous fun x => quickAngle x - x := hd.continuous.sub continuous_id
  have h3 : quickAngle (7 / 10) - 7 / 10 ≤ quickAngle a - a := by
    rcases le_total (7 / 10) a with h3 | h3
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hgc.continuousOn
        (fun x _ => (hg x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        ⟨by norm_num, h3⟩ ⟨ha.1.le, le_rfl⟩ h3
      rw [interior_Icc] at hx
      rw [(hg x).deriv, sub_nonneg]
      exact (h1 x (by rw [abs_of_pos hx.1]; exact hx.2)).le
    · refine antitoneOn_of_deriv_nonpos (convex_Ici a) hgc.continuousOn
        (fun x _ => (hg x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        self_mem_Ici h3 h3
      rw [interior_Ici] at hx
      rw [(hg x).deriv, sub_nonpos]
      exact (h2 x (hx.trans_le (le_abs_self x))).le
  obtain ⟨k, hk, h4⟩ := exists_quickAngle_eq_mul
  rw [h4 _ (by norm_num [abs_of_pos])] at h3
  have h5 : |t - quickAngle t| = |a - quickAngle a| := by
    rcases eq_or_eq_neg_of_abs_eq hta with rfl | rfl
    · rfl
    · rw [quickAngle_neg, ← abs_neg]
      ring_nf
  rw [h5, abs_sub_comm]
  exact lt_of_lt_of_le (by linarith [hk.1]) (le_abs_self _)

/-- **The path from the first to the second pleated surface.** -/
theorem IsRimmed.fderiv_folded_ne_zero (hc : IsRimmed c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q.1 ∈ markedPlane) (h0 : (1 - u) * foldedPleat c q + u * levelPleat c q = 0) :
    fderiv ℝ (fun q => (1 - u) * foldedPleat c q + u * levelPleat c q) q ≠ 0 := by
  intro h
  have hF : ∀ p, (1 - u) * foldedPleat c p + u * levelPleat c p =
      ((1 - u) * c p.1 + u * mixedLevel c p.1) + (p.2 - quickAngle p.2) := fun p => by
    rw [foldedPleat, levelPleat]
    ring
  have h1 : HasFDerivAt (fun q => (1 - u) * foldedPleat c q + u * levelPleat c q)
      (0 : ℂ × ℝ →L[ℝ] ℝ) q := by
    rw [← h]
    refine (((hc.contDiffOn_foldedPleat.contDiffAt ?_).differentiableAt (by simp)).const_mul _
      |>.add (((hc.contDiffOn_levelPleat.contDiffAt ?_).differentiableAt
        (by simp)).const_mul _)).hasFDerivAt <;>
    exact (isOpen_markedPlane.preimage continuous_fst).mem_nhds hq
  obtain ⟨h2, h3⟩ := hasFDerivAt_zero_prod h1
  simp only [hF] at h0 h2 h3
  have h4 : 7 / 5 < |(1 - u) * c q.1 + u * mixedLevel c q.1| := by
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
    refine lt_abs_sub_quickAngle (sub_eq_zero.1 (HasDerivAt.unique ?_ h3)).symm
    exact ((hasDerivAt_id q.2).sub ((contDiff_quickAngle.differentiable (by simp)
      q.2).hasDerivAt)).const_add _
  have h5 : 63 / 64 < |saddleLevel q.1| := by
    by_contra! h5
    have h6 := (convex_Icc (-1 : ℝ) 1).add_smul_sub_mem (abs_le.1 (hc.abs_lt hq h5).le)
      (abs_le.1 (abs_saddleLevel_le q.1)) (t := u * rimBump 34 200 2 q.1)
      ⟨mul_nonneg hu.1 (rimBump_nonneg ..),
        mul_le_one₀ hu.2 (rimBump_nonneg ..) (rimBump_le_one ..)⟩
    refine h4.not_ge ((abs_le.2 (mem_Icc.1 ?_)).trans (by norm_num : (1 : ℝ) ≤ 7 / 5))
    convert h6 using 1
    rw [mixedLevel, smul_eq_mul]
    ring
  obtain ⟨φ, a, ha, hφ, h6⟩ := hc.exists_hasDerivAt_level hu hq h5
  obtain ⟨h7, h8⟩ := sin_eq_zero_of_hasFDerivAt h2 hφ (hasDerivAt_const _ (q.2 - quickAngle q.2))
    (h6.mono fun w hw => by rw [hw])
  have h9 := abs_saddleLevel_lt hq
  rw [saddleLevel] at h5 h9
  rcases cos_eq_or_of_sin_eq_zero ((mul_eq_zero.1 h7).resolve_left (by linarith)) with e1 | e1 <;>
  rcases cos_eq_or_of_sin_eq_zero ((mul_eq_zero.1 h8).resolve_left (by linarith)) with e2 | e2 <;>
  exact absurd (And.intro h5 h9) (by rw [e1, e2]; norm_num)

end FurtherProofs.PropertyP
