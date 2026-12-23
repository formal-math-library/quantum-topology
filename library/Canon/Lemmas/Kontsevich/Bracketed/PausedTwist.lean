import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Tangle.Morse
import Canon.Tangle.StringLink

/-!
# Full twists at other heights

Two strands can turn once around each other with other heights than those of the full twist, as
long as half a turn later a strand is lower.  All these string links are isotopic to the full twist
with fixed ends.  One of them pauses: its strands are level for a while, so it is not in Morse
position.

## Main definitions

* `FurtherNotions.BracketedIntegral.twistAlong`: two strands that turn once around each other.
* `FurtherNotions.BracketedIntegral.pausedTwist`: such strands with level stretches.

## Main results

* `FurtherNotions.BracketedIntegral.fixedEndIsotopic_twistAlong`: the isotopy with the full twist.
* `FurtherNotions.BracketedIntegral.not_isMorse_pausedTwist`: level stretches are not Morse.
* `FurtherNotions.BracketedIntegral.exists_framed_pausedTwist`: the twist that pauses has a framing.
-/

open Set TangleB
open scoped ContDiff Real

noncomputable section

namespace FurtherNotions.BracketedIntegral

/-- Depths `g t` at which two strands can turn once around each other: half a turn later a strand
is deeper. -/
structure IsTwistDepth (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  zero : g 0 = 0
  one : g 1 = 1
  mem_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ Ioo (0 : ℝ) 1
  lt : ∀ t t', 0 ≤ t → t' ≤ 1 → t + 1 / 2 ≤ t' → g t < g t'

/-- The two strands that turn once around each other with the depth `g`. -/
def twistStrand (g : ℝ → ℝ) (i : Fin 2) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + twoHelixRadius i * Real.cos (2 * π * t), twoHelixRadius i * Real.sin (2 * π * t),
    1 - g t)

/-- The strands end over the points `1 / 4` and `3 / 4`. -/
theorem twistStrand_ends {g : ℝ → ℝ} (hg : IsTwistDepth g) (i : Fin 2) :
    twistStrand g i 0 = (![1 / 4, 3 / 4] i, 0, 1) ∧
      twistStrand g i 1 = (![1 / 4, 3 / 4] i, 0, 0) := by
  constructor <;> fin_cases i <;> norm_num [twistStrand, twoHelixRadius, hg.zero, hg.one]

/-- The strands neither meet each other nor themselves. -/
theorem twistStrand_injective {g : ℝ → ℝ} (hg : IsTwistDepth g) (i j : Fin 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, twistStrand g i t = twistStrand g j t' →
      i = j ∧ t = t' := by
  intro t ht t' ht' h
  simp only [twistStrand, Prod.mk.injEq, add_right_inj, sub_right_inj] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hr : ∀ i, twoHelixRadius i ≠ 0 := fun i => abs_pos.1 (by rw [abs_twoHelixRadius]; norm_num)
  have hs : Real.sin (2 * π * t - 2 * π * t') = 0 := by
    refine (mul_eq_zero.1 (?_ : twoHelixRadius i * twoHelixRadius j * _ = 0)).resolve_left
      (mul_ne_zero (hr i) (hr j))
    rw [Real.sin_sub]
    linear_combination twoHelixRadius j * Real.cos (2 * π * t') * hy -
      twoHelixRadius j * Real.sin (2 * π * t') * hx
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  have e : (n : ℝ) = 2 * (t - t') := mul_right_cancel₀ Real.pi_pos.ne' (hn.trans (by ring))
  obtain rfl : t = t' := by
    rcases lt_trichotomy n 0 with h | h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      exact absurd hz (hg.lt t t' ht.1 ht'.2 (by linarith)).ne
    · rw [h, Int.cast_zero] at e
      linarith
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact absurd hz (hg.lt t' t ht'.1 ht.2 (by linarith)).ne'
  refine ⟨twoHelixRadius_injective ?_, rfl⟩
  have h1 := Real.sin_sq_add_cos_sq (2 * π * t)
  linear_combination Real.cos (2 * π * t) * hx + Real.sin (2 * π * t) * hy -
    (twoHelixRadius i - twoHelixRadius j) * h1

/-- Two strands that turn once around each other with the depth `g`. -/
def twistAlong {g : ℝ → ℝ} (hg : IsTwistDepth g) : TangleB 2 0 :=
  ofStrands 1 1 one_pos one_pos (twistStrand g)
    (fun i => by
      have := hg.contDiff
      unfold twistStrand
      fun_prop)
    (fun i t _ h => by
      have hθ := (hasDerivAt_id t).const_mul (2 * π)
      have hd : HasDerivAt (twistStrand g i) _ t :=
        ((hθ.cos.const_mul (twoHelixRadius i)).const_add (1 / 2)).prodMk
          ((hθ.sin.const_mul (twoHelixRadius i)).prodMk
            ((hg.contDiff.differentiable (by simp) t).hasDerivAt.const_sub 1))
      rw [hd.deriv] at h
      have h1 := Real.sin_sq_add_cos_sq (2 * π * t)
      have h0 : twoHelixRadius i ≠ 0 := abs_pos.1 (by rw [abs_twoHelixRadius]; norm_num)
      simp [h0, Real.pi_ne_zero] at h
      simp [h.1, h.2.1] at h1)
    (twistStrand_injective hg)
    (fun i t ht => by
      obtain ⟨h1, h2, h3, h4, -⟩ := helixStrand_mem_openBox (c := 1 / 2) (w := 1) (a := 2 * π)
        (r := twoHelixRadius i) one_pos (by rw [abs_twoHelixRadius]; norm_num)
        (by rw [abs_twoHelixRadius]; norm_num) (by rw [abs_twoHelixRadius]; norm_num) ht
      have h := hg.mem_Ioo t ht
      exact ⟨h1, h2, h3, h4, sub_pos.2 h.2, sub_lt_self 1 h.1⟩)
    (fun i => by
      rw [(twistStrand_ends hg i).1]
      exact ⟨by fin_cases i <;> norm_num, by fin_cases i <;> norm_num, rfl, Or.inr rfl⟩)
    (fun i => by
      rw [(twistStrand_ends hg i).2]
      exact ⟨by fin_cases i <;> norm_num, by fin_cases i <;> norm_num, rfl, Or.inl rfl⟩)

/-- It is a string link. -/
theorem isStringLink_twistAlong {g : ℝ → ℝ} (hg : IsTwistDepth g) :
    (twistAlong hg).IsStringLink ![1 / 4, 3 / 4] :=
  ⟨rfl, fun i => twistStrand_ends hg i⟩

/-- Between two depths one can pass along a segment. -/
theorem IsTwistDepth.segment {g : ℝ → ℝ} (hg : IsTwistDepth g) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTwistDepth fun t => (1 - w) * g t + w * t where
  contDiff := (contDiff_const.mul hg.contDiff).add (contDiff_const.mul contDiff_id)
  zero := by simp [hg.zero]
  one := by simp [hg.one]
  mem_Ioo := fun t ht => (convex_Ioo (0 : ℝ) 1) (hg.mem_Ioo t ht) ht
    (sub_nonneg.2 hw.2) hw.1 (by ring)
  lt := fun t t' h0 h1 h => by
    have h2 := hg.lt t t' h0 h1 h
    rcases hw.1.eq_or_lt with rfl | hw0
    · simpa using h2
    · nlinarith [mul_nonneg (sub_nonneg.2 hw.2) (sub_pos.2 h2).le]

/-- At every depth the two strands are isotopic, with fixed ends, to the full twist. -/
theorem fixedEndIsotopic_twistAlong {g : ℝ → ℝ} (hg : IsTwistDepth g) :
    (twistAlong hg).FixedEndIsotopic (twoHelix 1 one_pos (2 * π) Real.sin_two_pi) := by
  have hw : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => twistAlong (hg.segment (hw u)), ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
    fun j => j.elim0⟩, fun u i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := hg.contDiff
    have h3 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    show ContDiff ℝ ∞ fun p : ℝ × ℝ => twistStrand (fun t => (1 - Real.smoothTransition p.1) * g t +
      Real.smoothTransition p.1 * t) i p.2
    unfold twistStrand
    fun_prop
  · exact (twistStrand_ends (hg.segment (hw u)) i).1.trans
      (twistStrand_ends (hg.segment (hw 0)) i).1.symm
  · exact (twistStrand_ends (hg.segment (hw u)) i).2.trans
      (twistStrand_ends (hg.segment (hw 0)) i).2.symm
  · refine isReparam_of_eqOn rfl rfl (fun i s _ => ?_) fun j => j.elim0
    simp [twistAlong, ofStrands, twistStrand]
  · refine isReparam_of_eqOn rfl rfl (fun i s _ => ?_) fun j => j.elim0
    simp [twistAlong, ofStrands, twistStrand, twoHelix_arc]

/-- A function that is constant between the times `3 / 16` and `5 / 16` and increases at all other
times. -/
def pauseStep (t : ℝ) : ℝ := expNegInvGlue (t - 5 / 16) - expNegInvGlue (3 / 16 - t)

/-- A depth that does not change between the times `3 / 16` and `5 / 16`. -/
def pause (t : ℝ) : ℝ := (pauseStep t - pauseStep 0) / (pauseStep 1 - pauseStep 0)

/-- The function `exp (-1 / x)` increases at the positive numbers. -/
theorem expNegInvGlue_lt {x y : ℝ} (h : x < y) (hy : 0 < y) :
    expNegInvGlue x < expNegInvGlue y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.pos_of_pos hy
  · rw [expNegInvGlue, expNegInvGlue, if_neg hx.not_ge, if_neg hy.not_ge, Real.exp_lt_exp]
    exact neg_lt_neg (inv_strictAnti₀ hx h)

/-- The value of the function after its constant stretch exceeds the earlier ones. -/
theorem pauseStep_lt {s t : ℝ} (h : s < t) (ht : 5 / 16 < t) : pauseStep s < pauseStep t := by
  have h1 := expNegInvGlue_lt (sub_lt_sub_right h (5 / 16)) (sub_pos.2 ht)
  have h2 := expNegInvGlue.monotone (sub_le_sub_left h.le (3 / 16))
  unfold pauseStep
  linarith

/-- The values of the function at positive times exceed the value at the time `0`. -/
theorem pauseStep_zero_lt {t : ℝ} (h : 0 < t) : pauseStep 0 < pauseStep t := by
  have h1 := expNegInvGlue.monotone (sub_le_sub_right h.le (5 / 16))
  have h2 := expNegInvGlue_lt (sub_lt_sub_left h (3 / 16)) (by norm_num)
  unfold pauseStep
  linarith

/-- Two strands can turn around each other with this depth. -/
theorem isTwistDepth_pause : IsTwistDepth pause where
  contDiff := by
    have h : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    unfold pause pauseStep
    fun_prop
  zero := by rw [pause, sub_self, zero_div]
  one := div_self (sub_pos.2 (pauseStep_zero_lt one_pos)).ne'
  mem_Ioo := fun t ht => by
    have h := sub_pos.2 (pauseStep_zero_lt one_pos)
    exact ⟨div_pos (sub_pos.2 (pauseStep_zero_lt ht.1)) h,
      (div_lt_one h).2 (sub_lt_sub_right (pauseStep_lt ht.2 (by norm_num)) _)⟩
  lt := fun t t' h0 h1 h => div_lt_div_of_pos_right
    (sub_lt_sub_right (pauseStep_lt (by linarith) (by linarith)) _)
    (sub_pos.2 (pauseStep_zero_lt one_pos))

/-- A full twist that pauses. -/
def pausedTwist : TangleB 2 0 :=
  twistAlong isTwistDepth_pause

/-- Between the times `3 / 16` and `5 / 16` its strands are level. -/
theorem pausedTwist_height (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (3 / 16 : ℝ) (5 / 16)) :
    (pausedTwist.arc i t).2.2 = (pausedTwist.arc i (1 / 4)).2.2 := by
  have h : ∀ {t : ℝ}, t ∈ Icc (3 / 16 : ℝ) (5 / 16) → pauseStep t = 0 := fun ht => by
    rw [pauseStep, expNegInvGlue.zero_of_nonpos (by linarith [ht.2]),
      expNegInvGlue.zero_of_nonpos (by linarith [ht.1]), sub_zero]
  show 1 - pause t = 1 - pause (1 / 4)
  rw [pause, pause, h ht, h (t := 1 / 4) (by constructor <;> norm_num)]

/-- It is not in Morse position. -/
theorem not_isMorse_pausedTwist : ¬ pausedTwist.IsMorse := by
  intro h
  have h1 : pausedTwist.arcHeight 0 =ᶠ[nhds (1 / 4)] fun _ => (pausedTwist.arc 0 (1 / 4)).2.2 :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) fun t ht =>
      pausedTwist_height 0 ht
  refine h.1 0 (1 / 4) (by norm_num) ?_ ?_
  · rw [h1.deriv_eq, deriv_const]
  · rw [h1.deriv.deriv_eq]
    simp

/-- The strands are nowhere parallel to the `y`-axis. -/
theorem deriv_pausedTwist (i : Fin 2) (t : ℝ) :
    (deriv (pausedTwist.arc i) t).1 ≠ 0 ∨ (deriv (pausedTwist.arc i) t).2.2 ≠ 0 := by
  have hθ := (hasDerivAt_id t).const_mul (2 * π)
  have he : ∀ x, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := fun x => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hs : HasDerivAt pause _ t := ((((he _).comp t ((hasDerivAt_id t).sub_const (5 / 16))).sub
    ((he _).comp t ((hasDerivAt_id t).const_sub (3 / 16)))).sub_const (pauseStep 0)).div_const
      (pauseStep 1 - pauseStep 0)
  have hd : HasDerivAt (twistStrand pause i) _ t :=
    ((hθ.cos.const_mul (twoHelixRadius i)).const_add (1 / 2)).prodMk
      ((hθ.sin.const_mul (twoHelixRadius i)).prodMk (hs.const_sub 1))
  show (deriv (twistStrand pause i) t).1 ≠ 0 ∨ (deriv (twistStrand pause i) t).2.2 ≠ 0
  rw [hd.deriv]
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have h0 : twoHelixRadius i ≠ 0 := abs_pos.1 (by rw [abs_twoHelixRadius]; norm_num)
  simp [h0, Real.pi_ne_zero] at h1
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h1
  have hn : (n : ℝ) = 2 * t := mul_right_cancel₀ Real.pi_pos.ne' (hn.trans (by ring))
  have h3 := (sub_pos.2 (pauseStep_zero_lt one_pos)).ne'
  simp [h3] at h2
  have hpos : ∀ x, 0 ≤ (x ^ 2)⁻¹ * expNegInvGlue x := fun x =>
    mul_nonneg (inv_nonneg.2 (sq_nonneg x)) (expNegInvGlue.nonneg x)
  have hz : ∀ x, (x ^ 2)⁻¹ * expNegInvGlue x = 0 → x ≤ 0 := fun x h => not_lt.1 fun hx =>
    (mul_pos (inv_pos.2 (pow_pos hx 2)) (expNegInvGlue.pos_of_pos hx)).ne' h
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (hpos _) (hpos _)).1 h2
  have h6 : (0 : ℝ) < n := by linarith [hz _ h5]
  have h7 : (n : ℝ) < 1 := by linarith [hz _ h4]
  have h8 : 0 < n ∧ n < 1 := by exact_mod_cast And.intro h6 h7
  omega

/-- The full twist that pauses carries a framing with the framing numbers zero. -/
theorem exists_framed_pausedTwist : ∃ L : FramedTangleB 2 0, L.toTangleB = pausedTwist ∧
    ∀ i, L.framingNumber i = 0 := by
  obtain ⟨L, hL, -, h⟩ := (FramedTangleB.blackboard pausedTwist (fun i t _ => deriv_pausedTwist i t)
    fun j => j.elim0).exists_framingNumber_eq 0
  exact ⟨L, hL, fun i => (h i).trans Int.cast_zero⟩

end FurtherNotions.BracketedIntegral
