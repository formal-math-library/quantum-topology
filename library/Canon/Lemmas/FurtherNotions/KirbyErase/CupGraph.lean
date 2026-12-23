/-
In the coordinates of the page through the feet of a standing 1-handle a cup is a graph.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Shapes
import Canon.Lemmas.Tangle.Reparam

/-!
# Cups are graphs

The coordinate `FurtherNotions.KirbyErase.page` on the page through the two feet of a standing 1-handle
carries every cup with the middle `0` to the graph of a smooth function, and the points outside the
cup to the points below the graph.

## Main results

* `FurtherNotions.KirbyErase.exists_cupGraph`: cups are graphs.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyErase

variable {b h₀ η : ℝ}

/-- The function `flare` lies above the diagonal. -/
theorem le_flare (u : ℝ) : u ≤ flare u := by
  rw [flare]
  obtain h | h := le_total u 1
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.smoothTransition.le_one u))]
  · rw [Real.smoothTransition.one_of_one_le h]
    linarith

/-- The quotient `u / flare u` grows. -/
theorem mul_flare_le {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) : u * flare w ≤ w * flare u := by
  obtain hw | hw := le_total 1 w
  · rw [flare_of_one_le hw, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_flare u) (hu.trans h)
  · have h1 := mul_nonneg (mul_nonneg hu (sub_nonneg.2 hw))
      (sub_nonneg.2 (Real.smoothTransition.monotone h))
    have h2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.smoothTransition.le_one u))
    rw [flare, flare]
    linarith

/-- The first coordinate along a cup grows. -/
theorem monotone_arch (hb : 0 ≤ b) (h c : ℝ) : Monotone fun v => (arch b h c v).1 := by
  refine monotone_of_odd_of_monotoneOn_nonneg (fun v => by rw [arch_neg]) fun v hv w hw hvw => ?_
  have h1 := Real.sqrt_pos.2 (flare_pos (v ^ 2))
  have h2 := Real.sqrt_pos.2 (flare_pos (w ^ 2))
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ h1 h2).2 ?_) hb
  refine (pow_le_pow_iff_left₀ (mul_nonneg hv h2.le) (mul_nonneg hw h1.le) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (flare_pos _).le, Real.sq_sqrt (flare_pos _).le]
  exact mul_flare_le (sq_nonneg v) (pow_le_pow_left₀ hv hvw 2)

/-- Along a cup the first coordinate of the page is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_page (hb : 0 < b) (hh : 0 < h₀) (hη : 0 < η) :
    TangleB.IsIncrDiffeo fun v => (page η (arch b h₀ 1 v).1 (arch b h₀ 1 v).2).re := by
  have hA : ContDiff ℝ ∞ fun v => (arch b h₀ 1 v).1 := contDiff_fst.comp (contDiff_arch b h₀ 1)
  have hB : ContDiff ℝ ∞ fun v => (arch b h₀ 1 v).2 := contDiff_snd.comp (contDiff_arch b h₀ 1)
  refine ⟨(contDiff_const.mul hA).mul hB, fun v => ?_, ?_⟩
  · have hA' := (hA.differentiable (by simp) v).hasDerivAt
    have hB' : HasDerivAt (fun v : ℝ => h₀ + 1 * v ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_pow 2 v).const_mul 1).const_add h₀
    have h0 : 0 ≤ deriv (fun v => (arch b h₀ 1 v).1) v := (monotone_arch hb.le h₀ 1).deriv_nonneg
    change 0 < deriv ((fun v => 2 * η * (arch b h₀ 1 v).1) * fun v => h₀ + 1 * v ^ 2) v
    rw [((hA'.const_mul (2 * η)).mul hB').deriv]
    have hB0 : 0 < h₀ + 1 * v ^ 2 := by positivity
    obtain rfl | hv := eq_or_ne v 0
    · have hk : DifferentiableAt ℝ (fun v : ℝ => √(flare (v ^ 2))) 0 :=
        (((contDiff_flare.comp (contDiff_id.pow 2)).sqrt fun v => (flare_pos _).ne').differentiable
          (by simp)) 0
      have h1 : flare ((0 : ℝ) ^ 2) = 1 := flare_of_nonpos (by simp)
      have h2 := ((hasDerivAt_id (0 : ℝ)).div hk.hasDerivAt (by rw [h1]; simp)).const_mul b
      have h3 : deriv (fun v => (arch b h₀ 1 v).1) 0 = b := by
        refine h2.deriv.trans ?_
        rw [h1]
        simp
      rw [h3, mul_zero, mul_zero, add_zero]
      positivity
    · have h1 : 0 < (arch b h₀ 1 v).1 * v := by
        have hq := Real.sqrt_pos.2 (flare_pos (v ^ 2))
        have e : (arch b h₀ 1 v).1 * v = b * (v ^ 2 / √(flare (v ^ 2))) := by
          rw [arch]
          ring
        rw [e]
        positivity
      have h2 : 0 ≤ 2 * η * deriv (fun v => (arch b h₀ 1 v).1) v * (h₀ + 1 * v ^ 2) := by positivity
      have h3 : 0 < 2 * η * ((arch b h₀ 1 v).1 * v) * 2 := by positivity
      linarith
  · have hc : ContDiff ℝ ∞ fun v => 2 * η * (arch b h₀ 1 v).1 * (arch b h₀ 1 v).2 :=
      (contDiff_const.mul hA).mul hB
    have ht : Tendsto (fun v => 2 * η * (arch b h₀ 1 v).1 * (arch b h₀ 1 v).2) atTop atTop := by
      refine Tendsto.congr' ?_ ((tendsto_atTop_add_const_left _ h₀ ((tendsto_pow_atTop
        two_ne_zero).const_mul_atTop one_pos)).const_mul_atTop (by positivity : 0 < 2 * η * b))
      filter_upwards [eventually_ge_atTop 1] with v hv
      rw [arch_of_one_le hv]
    refine hc.continuous.surjective ht ((tendsto_neg_atTop_atBot.comp
      (ht.comp tendsto_neg_atBot_atTop)).congr fun v => ?_)
    simp only [comp_apply, arch_neg]
    ring

/-- **Cups are graphs.**  In the coordinate of the page the points of a cup are those of the graph
of a smooth function, and the points outside the cup lie below the graph. -/
theorem exists_cupGraph (hb : 0 < b) (hh : 0 < h₀) (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ ξ h, 0 < h →
      ((page η ξ h).im < g (page η ξ h).re ↔
        b ^ 2 * (h - h₀) < ξ ^ 2 * flare (h - h₀)) ∧
      ((page η ξ h).im = g (page η ξ h).re ↔
        b ^ 2 * (h - h₀) = ξ ^ 2 * flare (h - h₀)) := by
  have hX := isIncrDiffeo_page hb hh hη
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ∀ x,
      (page η (arch b h₀ 1 (σ x)).1 (arch b h₀ 1 (σ x)).2).re = x :=
    ⟨_, hX.invFun.contDiff, hX.apply_invFun⟩
  have hc := (contDiff_arch b h₀ 1).comp hσ
  refine ⟨fun x => (page η (arch b h₀ 1 (σ x)).1 (arch b h₀ 1 (σ x)).2).im,
    ((contDiff_const.mul (contDiff_snd.comp hc)).pow 2).sub ((contDiff_fst.comp hc).pow 2),
    fun ξ h h0 => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = σ (page η ξ h).re := ⟨_, rfl⟩
  have h1 := hσ' (page η ξ h).re
  rw [← hv] at h1
  dsimp only
  rw [← hv]
  have h2 : (arch b h₀ 1 v).1 ^ 2 * flare (v ^ 2) = b ^ 2 * v ^ 2 := by
    have := (exists_arch_iff (h := h₀) hb one_ne_zero).1 ⟨v, rfl⟩
    simpa [arch] using this
  have h3 : (arch b h₀ 1 v).2 = h₀ + v ^ 2 := by simp [arch]
  generalize (arch b h₀ 1 v).1 = x at h1 h2 ⊢
  rw [h3] at h1 ⊢
  have h4 : ξ * h = x * (h₀ + v ^ 2) := by
    have : 2 * η * x * (h₀ + v ^ 2) = 2 * η * ξ * h := h1
    have : 2 * η * (ξ * h) = 2 * η * (x * (h₀ + v ^ 2)) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  change ((η * h) ^ 2 - ξ ^ 2 < (η * (h₀ + v ^ 2)) ^ 2 - x ^ 2 ↔ _) ∧
    ((η * h) ^ 2 - ξ ^ 2 = (η * (h₀ + v ^ 2)) ^ 2 - x ^ 2 ↔ _)
  have h5 : 0 < h₀ + v ^ 2 := by positivity
  have h6 : ξ ^ 2 * h ^ 2 = x ^ 2 * (h₀ + v ^ 2) ^ 2 := by rw [← mul_pow, h4, mul_pow]
  have hf := flare_pos (v ^ 2)
  have hu := flare_pos (h - h₀)
  obtain hlt | rfl | hgt := lt_trichotomy h (h₀ + v ^ 2)
  · have a1 : h ^ 2 < (h₀ + v ^ 2) ^ 2 := pow_lt_pow_left₀ hlt h0.le two_ne_zero
    have a2 : x ^ 2 ≤ ξ ^ 2 := le_of_mul_le_mul_right
      (h6 ▸ mul_le_mul_of_nonneg_left a1.le (sq_nonneg x)) (pow_pos h0 2)
    have a3 : (η * h) ^ 2 - ξ ^ 2 < (η * (h₀ + v ^ 2)) ^ 2 - x ^ 2 := by
      rw [mul_pow, mul_pow]
      linarith [mul_lt_mul_of_pos_left a1 (pow_pos hη 2)]
    have a4 : b ^ 2 * (h - h₀) < ξ ^ 2 * flare (h - h₀) := by
      obtain hn | hn := lt_or_ge (h - h₀) 0
      · exact (mul_neg_of_pos_of_neg (by positivity) hn).trans_le (mul_nonneg (sq_nonneg _) hu.le)
      have b1 : 0 < v ^ 2 := by linarith
      have b2 : 0 < x ^ 2 := pos_of_mul_pos_left (h2 ▸ by positivity) hf.le
      have b3 : x ^ 2 < ξ ^ 2 := lt_of_mul_lt_mul_right
        (h6 ▸ mul_lt_mul_of_pos_left a1 b2) (sq_nonneg h)
      have b4 := mul_flare_le hn (by linarith : h - h₀ ≤ v ^ 2)
      refine lt_of_le_of_lt (le_of_mul_le_mul_right ?_ hf) (mul_lt_mul_of_pos_right b3 hu)
      linarith [mul_le_mul_of_nonneg_left b4 (sq_nonneg b), congrArg (· * flare (h - h₀)) h2]
    exact ⟨iff_of_true a3 a4, iff_of_false a3.ne a4.ne⟩
  · obtain rfl : ξ = x := mul_right_cancel₀ h5.ne' h4
    rw [add_sub_cancel_left, h2]
    simp
  · have a1 : (h₀ + v ^ 2) ^ 2 < h ^ 2 := pow_lt_pow_left₀ hgt h5.le two_ne_zero
    have a2 : ξ ^ 2 ≤ x ^ 2 := le_of_mul_le_mul_right
      (h6 ▸ mul_le_mul_of_nonneg_left a1.le (sq_nonneg x)) (pow_pos h0 2)
    have a3 : (η * (h₀ + v ^ 2)) ^ 2 - x ^ 2 < (η * h) ^ 2 - ξ ^ 2 := by
      rw [mul_pow, mul_pow]
      linarith [mul_lt_mul_of_pos_left a1 (pow_pos hη 2)]
    have a4 : ξ ^ 2 * flare (h - h₀) < b ^ 2 * (h - h₀) := by
      obtain hx | hx := (sq_nonneg x).eq_or_lt
      · have b1 : ξ ^ 2 = 0 := le_antisymm (hx ▸ a2) (sq_nonneg ξ)
        have b2 : 0 < h - h₀ := by linarith [sq_nonneg v]
        rw [b1, zero_mul]
        positivity
      have b3 : ξ ^ 2 < x ^ 2 := lt_of_mul_lt_mul_right
        (h6 ▸ mul_lt_mul_of_pos_left a1 hx) (sq_nonneg h)
      have b4 := mul_flare_le (sq_nonneg v) (by linarith : v ^ 2 ≤ h - h₀)
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right b3 hu) (le_of_mul_le_mul_right ?_ hf)
      linarith [mul_le_mul_of_nonneg_left b4 (sq_nonneg b), congrArg (· * flare (h - h₀)) h2]
    exact ⟨iff_of_false a3.not_gt a4.not_gt, iff_of_false a3.ne' a4.ne'⟩

end FurtherNotions.KirbyErase

end
