/-
The periodic change of a curve by one jog.
-/
import Canon.Lemmas.Analysis.PeriodizeWindow
import Canon.Lemmas.Knot.RectSurface.Ordered.Profile
import Canon.Lemmas.Knot.RectSurface.Rail

/-!
# One jog of a curve

For two different directions `i`, `j` of the plane, the change `jogField` moves a curve in the
direction `i` by a jump at the time `t` that is taken back on `[l, u]`, makes its `j`-coordinate
wait at `t`, and dips its height there.  It is made periodic in `Knot.SpineModel.exists_jog`, and
`Knot.SpineModel.abs_jogField_le` bounds it.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- The change of the curve `c` by a jog. -/
def jogField (c : ℝ → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) (t e l u w K θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun x => if x = i then w * (ramp (t - e / 2) (t + e / 2) θ - ramp l u θ)
    else if x = j then c (pause t e θ) j - c θ j else K * dip t e θ

variable {c : ℝ → EuclideanSpace ℝ (Fin 3)} {i j : Fin 3} {t e l u w K θ s₀ rad : ℝ}

theorem jogField_fst (c : ℝ → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) (t e l u w K θ : ℝ) :
    jogField c i j t e l u w K θ i = w * (ramp (t - e / 2) (t + e / 2) θ - ramp l u θ) :=
  if_pos rfl

theorem jogField_snd (c : ℝ → EuclideanSpace ℝ (Fin 3)) (hij : j ≠ i) (t e l u w K θ : ℝ) :
    jogField c i j t e l u w K θ j = c (pause t e θ) j - c θ j :=
  (if_neg hij).trans (if_pos rfl)

theorem jogField_height (c : ℝ → EuclideanSpace ℝ (Fin 3)) (hi : (2 : Fin 3) ≠ i)
    (hj : (2 : Fin 3) ≠ j) (t e l u w K θ : ℝ) :
    jogField c i j t e l u w K θ 2 = K * dip t e θ :=
  (if_neg hi).trans (if_neg hj)

theorem contDiff_jogField (hc : ContDiff ℝ ∞ c) (i j : Fin 3) (t e l u w K : ℝ) :
    ContDiff ℝ ∞ (jogField c i j t e l u w K) := by
  rw [contDiff_euclidean]
  intro x
  show ContDiff ℝ ∞ fun θ => if x = i then w * (ramp (t - e / 2) (t + e / 2) θ - ramp l u θ)
    else if x = j then c (pause t e θ) j - c θ j else K * dip t e θ
  have hj' : ContDiff ℝ ∞ fun θ => c θ j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hc
  split_ifs
  exacts [contDiff_const.mul ((contDiff_ramp _ _).sub (contDiff_ramp _ _)),
    (hj'.comp (contDiff_pause t e)).sub hj', contDiff_const.mul (contDiff_dip t e)]

theorem deriv_jogField_fst (hc : ContDiff ℝ ∞ c) (i j : Fin 3) (t e l u w K θ : ℝ) :
    deriv (jogField c i j t e l u w K) θ i =
      w * (deriv (ramp (t - e / 2) (t + e / 2)) θ - deriv (ramp l u) θ) := by
  refine (Rail.hasDerivAt_coord ((contDiff_jogField hc i j t e l u w K).differentiable (by simp) θ)
    i).unique ?_
  simp only [jogField_fst]
  exact ((((contDiff_ramp _ _).differentiable (by simp) θ).hasDerivAt.sub
    (((contDiff_ramp _ _).differentiable (by simp) θ).hasDerivAt)).const_mul w)

theorem deriv_jogField_snd (hc : ContDiff ℝ ∞ c) (hij : j ≠ i) (t e l u w K θ : ℝ) :
    deriv (jogField c i j t e l u w K) θ j =
      deriv c (pause t e θ) j * deriv (pause t e) θ - deriv c θ j := by
  refine (Rail.hasDerivAt_coord ((contDiff_jogField hc i j t e l u w K).differentiable (by simp) θ)
    j).unique ?_
  simp only [jogField_snd c hij]
  exact ((Rail.hasDerivAt_coord (hc.differentiable (by simp) _) j).comp θ
    ((contDiff_pause t e).differentiable (by simp) θ).hasDerivAt).sub
      (Rail.hasDerivAt_coord (hc.differentiable (by simp) θ) j)

theorem deriv_jogField_height (hc : ContDiff ℝ ∞ c) (hi : (2 : Fin 3) ≠ i) (hj : (2 : Fin 3) ≠ j)
    (t e l u w K θ : ℝ) :
    deriv (jogField c i j t e l u w K) θ 2 = K * deriv (dip t e) θ := by
  refine (Rail.hasDerivAt_coord ((contDiff_jogField hc i j t e l u w K).differentiable (by simp) θ)
    2).unique ?_
  simp only [jogField_height c hi hj]
  exact ((contDiff_dip t e).differentiable (by simp) θ).hasDerivAt.const_mul K

/-- Away from the jump, the wait and the way back the change does not move. -/
theorem deriv_jogField_eq_zero (hc : ContDiff ℝ ∞ c) (hij : j ≠ i) (hi : (2 : Fin 3) ≠ i)
    (hj : (2 : Fin 3) ≠ j) (he : 0 < e) (hlu : l < u) (h : e ≤ |θ - t|) (h' : θ ∉ Ioo l u)
    (w K : ℝ) : deriv (jogField c i j t e l u w K) θ = 0 := by
  have h0 : θ ∉ Ioo (t - e / 2) (t + e / 2) := fun hm => by
    linarith [abs_lt.2 ⟨show -(e / 2) < θ - t by linarith [hm.1],
      show θ - t < e / 2 by linarith [hm.2]⟩]
  ext x
  have hx : x = i ∨ x = j ∨ x = 2 := by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  rcases hx with rfl | rfl | rfl
  · rw [deriv_jogField_fst hc, deriv_ramp_eq_zero (by linarith) h0, deriv_ramp_eq_zero hlu h']
    simp
  · rw [deriv_jogField_snd hc hij, deriv_pause_eq_one he h, pause_of_ge he h]
    simp
  · rw [deriv_jogField_height hc hi hj, deriv_dip_eq_zero he h]
    simp

/-- Outside a window containing the jog the change vanishes. -/
theorem jogField_eq_zero (he : 0 < e) (hlu : l < u) (ht : |t - s₀| + e ≤ rad)
    (hl : |l - s₀| ≤ rad) (hu : |u - s₀| ≤ rad) (h : rad ≤ |θ - s₀|) (i j : Fin 3) (w K : ℝ) :
    jogField c i j t e l u w K θ = 0 := by
  rw [abs_le] at hl hu
  have h1 : t - s₀ ≤ |t - s₀| := le_abs_self _
  have h2 : -(t - s₀) ≤ |t - s₀| := neg_le_abs _
  have hfar : e ≤ |θ - t| := by
    rcases le_abs.1 h with h | h
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  have hjump : ramp (t - e / 2) (t + e / 2) θ = ramp l u θ := by
    rcases le_abs.1 h with h | h
    · rw [ramp_of_ge (by linarith) (by linarith), ramp_of_ge hlu (by linarith)]
    · rw [ramp_of_le (by linarith) (by linarith), ramp_of_le hlu (by linarith)]
  ext x
  show (if x = i then w * (ramp (t - e / 2) (t + e / 2) θ - ramp l u θ)
    else if x = j then c (pause t e θ) j - c θ j else K * dip t e θ) = (0 : ℝ)
  split_ifs
  · rw [hjump, sub_self, mul_zero]
  · rw [pause_of_ge he hfar, sub_self]
  · rw [dip_eq_zero he hfar, mul_zero]

theorem abs_jogField_le {L : ℝ} (hc : ContDiff ℝ ∞ c) (hL : ∀ θ x, |deriv c θ x| ≤ L)
    (he : 0 < e) (i j x : Fin 3) (t l u w K θ : ℝ) :
    |jogField c i j t e l u w K θ x| ≤ |w| + L * e + |K| * e := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 0)
  show |if x = i then w * (ramp (t - e / 2) (t + e / 2) θ - ramp l u θ)
    else if x = j then c (pause t e θ) j - c θ j else K * dip t e θ| ≤ _
  split_ifs
  · have h1 : |ramp (t - e / 2) (t + e / 2) θ - ramp l u θ| ≤ 1 := by
      have a1 := ramp_mem (t - e / 2) (t + e / 2) θ
      have a2 := ramp_mem l u θ
      exact abs_sub_le_iff.2 ⟨by linarith [a1.2, a2.1], by linarith [a2.2, a1.1]⟩
    rw [abs_mul]
    nlinarith [mul_le_of_le_one_right (abs_nonneg w) h1, mul_nonneg hL0 he.le, abs_nonneg K]
  · have h1 : |pause t e θ - θ| ≤ e := by
      rcases le_or_gt e |θ - t| with h | h
      · rw [pause_of_ge he h, sub_self, abs_zero]
        exact he.le
      · have e1 : pause t e θ - θ =
            (θ - t) * (Real.smoothTransition ((4 * ((θ - t) / e) ^ 2 - 1) / 3) - 1) := by
          rw [pause]
          ring
        rw [e1, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans h.le
        have a1 := Real.smoothTransition.le_one ((4 * ((θ - t) / e) ^ 2 - 1) / 3)
        have a2 := Real.smoothTransition.nonneg ((4 * ((θ - t) / e) ^ 2 - 1) / 3)
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have h2 : |c (pause t e θ) j - c θ j| ≤ L * |pause t e θ - θ| :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (Rail.hasDerivAt_coord (hc.differentiable (by simp) y) j).hasDerivWithinAt)
        (fun y _ => hL y j) (mem_univ θ) (mem_univ (pause t e θ))
    nlinarith [mul_le_mul_of_nonneg_left h1 hL0, abs_nonneg w, mul_nonneg (abs_nonneg K) he.le]
  · rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (abs_dip_le (t := t) he.le θ) (abs_nonneg K),
      abs_nonneg w, mul_nonneg hL0 he.le]

/-- Every time has a translate in a window of one period. -/
theorem exists_translate (θ s₀ : ℝ) : ∃ n : ℤ, |θ + n * (2 * π) - s₀| ≤ π :=
  ⟨-round ((θ - s₀) / (2 * π)), le_of_eq_of_le (congrArg _ (by push_cast; ring))
    (Analysis.abs_sub_two_pi_mul_round_sub_le θ s₀)⟩

/-- The translates of a time are either equal to another time or bounded away from it. -/
theorem exists_translate_dist (x t : ℝ) :
    ∃ η > 0, ∀ n : ℤ, x + n * (2 * π) = t ∨ η ≤ |x + n * (2 * π) - t| := by
  obtain ⟨n₀, hn₀⟩ := exists_translate x t
  by_cases h0 : x + n₀ * (2 * π) = t
  · refine ⟨π, Real.pi_pos, fun n => ?_⟩
    rcases eq_or_ne n n₀ with rfl | hne
    · exact Or.inl h0
    · refine Or.inr ?_
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - n₀| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      rw [show x + n * (2 * π) - t = (n - n₀ : ℝ) * (2 * π) by rw [← h0]; ring, abs_mul,
        abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
  · refine ⟨min π |x + n₀ * (2 * π) - t|, lt_min Real.pi_pos (abs_pos.2 (sub_ne_zero.2 h0)),
      fun n => Or.inr ?_⟩
    rcases eq_or_ne n n₀ with rfl | hne
    · exact min_le_right _ _
    · refine (min_le_left _ _).trans ?_
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - n₀| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h2 := abs_sub (x + n * (2 * π) - t) (x + n₀ * (2 * π) - t)
      rw [show x + n * (2 * π) - t - (x + n₀ * (2 * π) - t) = (n - n₀ : ℝ) * (2 * π) by ring,
        abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.two_pi_pos]

/-- A function vanishing outside a window shorter than the period extends periodically from it,
with its derivative. -/
theorem exists_periodic_of_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hrad : rad < π)
    (h0 : ∀ θ, rad ≤ |θ - s₀| → f θ = 0) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ Periodic F (2 * π) ∧
      ∀ θ, |θ - s₀| ≤ π → F θ = f θ ∧ deriv F θ = deriv f θ := by
  obtain ⟨B, hB, hper, heq⟩ := Analysis.exists_periodic_eq_window
    (B₀ := fun _ => f) (hf.comp contDiff_snd) hrad fun _ => h0
  have heqf : ∀ θ, |θ - s₀| < 2 * π - rad → B 0 θ = f θ := fun θ hθ => by
    rcases le_or_gt |θ - s₀| π with h | h
    · exact heq 0 θ h
    · obtain ⟨n, hn⟩ := exists_translate θ s₀
      have hn0 : n ≠ 0 := fun hz => by
        simp only [hz, Int.cast_zero, zero_mul, add_zero] at hn
        linarith
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h3 : 2 * π ≤ |θ + n * (2 * π) - s₀| + |θ - s₀| := by
        have h4 := abs_sub (θ + n * (2 * π) - s₀) (θ - s₀)
        rw [show θ + n * (2 * π) - s₀ - (θ - s₀) = n * (2 * π) by ring, abs_mul,
          abs_of_pos Real.two_pi_pos] at h4
        nlinarith [Real.two_pi_pos]
      rw [h0 θ (by linarith), ← (hper 0).int_mul n θ]
      rw [heq 0 _ hn, h0 _ (by linarith)]
  refine ⟨B 0, hB.comp (contDiff_const.prodMk contDiff_id), hper 0, fun θ hθ => ?_⟩
  refine ⟨heq 0 θ hθ, Filter.EventuallyEq.deriv_eq ?_⟩
  have hlt : |θ - s₀| < 2 * π - rad := by linarith
  filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds
    hlt] with x hx
  exact heqf x hx

/-- **One jog, made periodic.** -/
theorem exists_jog (hc : ContDiff ℝ ∞ c) (i j : Fin 3) (w K : ℝ) (he : 0 < e) (hlu : l < u)
    (hrad : rad < π) (ht : |t - s₀| + e ≤ rad) (hl : |l - s₀| ≤ rad) (hu : |u - s₀| ≤ rad) :
    ∃ Δ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Δ ∧ Periodic Δ (2 * π) ∧
      ∀ θ, |θ - s₀| ≤ π → Δ θ = jogField c i j t e l u w K θ ∧
        deriv Δ θ = deriv (jogField c i j t e l u w K) θ :=
  exists_periodic_of_window (contDiff_jogField hc i j t e l u w K) hrad
    fun _ h => jogField_eq_zero he hlu ht hl hu h i j w K

end Knot.SpineModel

end
