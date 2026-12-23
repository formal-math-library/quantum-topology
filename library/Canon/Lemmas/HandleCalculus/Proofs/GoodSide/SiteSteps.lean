/-
The steps of which the good domain of a slide is made.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Steps for the good domain of a slide

A wall is a smooth function which vanishes up to a threshold and from there on increases strictly
without bound. A blend of a base function with another one keeps the other one where the base is
low and forgets it where the base is near zero.

## Main definitions

* `HandleCalculus.Site.wall c d`, `HandleCalculus.Site.blend L R A`.
-/

noncomputable section

open Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Site

/-- Zero up to zero, then strictly increasing, the identity from one on. -/
def rise (v : ℝ) : ℝ := v * smoothTransition v

/-- Zero up to `c`, then strictly increasing, at least one from `d` on. -/
def wall (c d u : ℝ) : ℝ := rise ((u - c) / (d - c))

/-- The rise is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise := contDiff_id.mul smoothTransition.contDiff

/-- A wall is smooth. -/
theorem contDiff_wall (c d : ℝ) : ContDiff ℝ ∞ (wall c d) :=
  contDiff_rise.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The rise is not negative. -/
theorem rise_nonneg (v : ℝ) : 0 ≤ rise v := by
  rcases le_or_gt v 0 with h | h
  · simp [rise, smoothTransition.zero_of_nonpos h]
  · exact mul_nonneg h.le (smoothTransition.nonneg v)

/-- The rise is monotone. -/
theorem monotone_rise : Monotone rise := fun a b hab => by
  rcases le_or_gt a 0 with h | h
  · simpa [rise, smoothTransition.zero_of_nonpos h] using rise_nonneg b
  · exact mul_le_mul hab (smoothTransition.monotone hab) (smoothTransition.nonneg a)
      (h.le.trans hab)

variable {c d u : ℝ}

/-- A wall is not negative. -/
theorem wall_nonneg (c d u : ℝ) : 0 ≤ wall c d u := rise_nonneg _

/-- Up to the threshold a wall vanishes. -/
theorem wall_eq_zero (hcd : c < d) (hu : u ≤ c) : wall c d u = 0 := by
  simp [wall, rise, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) (sub_pos.2 hcd).le)]

/-- From the second threshold on a wall is at least one. -/
theorem one_le_wall (hcd : c < d) (hu : d ≤ u) : 1 ≤ wall c d u := by
  have h : 1 ≤ (u - c) / (d - c) := by
    rw [one_le_div (sub_pos.2 hcd)]
    linarith
  simpa [wall, rise, smoothTransition.one_of_one_le h] using h

/-- A wall is monotone. -/
theorem monotone_wall (hcd : c < d) : Monotone (wall c d) := fun _ _ h =>
  monotone_rise (div_le_div_of_nonneg_right (sub_le_sub_right h c) (sub_pos.2 hcd).le)

/-- A wall has a derivative everywhere. -/
theorem hasDerivAt_wall (c d u : ℝ) : HasDerivAt (wall c d) (deriv (wall c d) u) u :=
  ((contDiff_wall c d).differentiable (by simp) u).hasDerivAt

/-- Its derivative is not negative. -/
theorem deriv_wall_nonneg (hcd : c < d) : 0 ≤ deriv (wall c d) u := (monotone_wall hcd).deriv_nonneg

/-- Where a wall vanishes its derivative vanishes. -/
theorem deriv_wall_eq_zero (h : wall c d u = 0) : deriv (wall c d) u = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by rw [h]; exact wall_nonneg c d v)

/-- Where a wall is positive it increases strictly. -/
theorem deriv_wall_pos (hcd : c < d) (h : 0 < wall c d u) : 0 < deriv (wall c d) u := by
  have hu : c < u := by
    by_contra! hu
    exact h.ne' (wall_eq_zero hcd hu)
  set v := (u - c) / (d - c)
  have hv : 0 < v := div_pos (sub_pos.2 hu) (sub_pos.2 hcd)
  have hS : HasDerivAt smoothTransition (deriv smoothTransition v) v :=
    ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) v).hasDerivAt
  have hr : HasDerivAt rise (1 * smoothTransition v + v * deriv smoothTransition v) v :=
    (hasDerivAt_id' v).mul hS
  have hd : HasDerivAt (wall c d)
      ((1 * smoothTransition v + v * deriv smoothTransition v) * (1 / (d - c))) u :=
    hr.comp u (((hasDerivAt_id' u).sub_const c).div_const (d - c))
  rw [hd.deriv]
  have := smoothTransition.pos_of_pos hv
  have := smoothTransition.monotone.deriv_nonneg (x := v)
  have := sub_pos.2 hcd
  positivity

/-- The weight with which a blend forgets its second function. -/
def forget (L R : ℝ) : ℝ := smoothTransition (2 * R / L + 3 / 2)

/-- The second function where the base is low, nothing of it near the level zero. -/
def blend (L R A : ℝ) : ℝ := R + (1 - forget L R) * A

/-- The weight is smooth. -/
theorem contDiff_forget (L : ℝ) : ContDiff ℝ ∞ (forget L) :=
  smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const L).add
    contDiff_const)

variable {L R A : ℝ}

/-- Low down nothing is forgotten. -/
theorem forget_eq_zero (hL : 0 < L) (h : R ≤ -3 * L / 4) : forget L R = 0 := by
  have h' : R / L ≤ -3 / 4 := by rw [div_le_iff₀ hL]; linarith
  exact smoothTransition.zero_of_nonpos (by rw [mul_div_assoc]; linarith)

/-- Near the level zero everything is forgotten. -/
theorem forget_eq_one (hL : 0 < L) (h : -L / 4 ≤ R) : forget L R = 1 := by
  have h' : -1 / 4 ≤ R / L := by rw [le_div_iff₀ hL]; linarith
  exact smoothTransition.one_of_one_le (by rw [mul_div_assoc]; linarith)

/-- A blend is not positive exactly where its base is not, if the other function is small. -/
theorem blend_nonpos_iff (hL : 0 < L) (hA : R ≤ 0 → |A| < L / 4) : blend L R A ≤ 0 ↔ R ≤ 0 := by
  rcases le_or_gt (-L / 4) R with h | h
  · simp [blend, forget_eq_one hL h]
  · have hR : R ≤ 0 := by linarith
    refine iff_of_true ?_ hR
    have h0 : 0 ≤ forget L R := smoothTransition.nonneg _
    have h1 : forget L R ≤ 1 := smoothTransition.le_one _
    have := abs_lt.1 (hA hR)
    rw [blend]
    nlinarith

/-- The condition under which a blend increases where both functions do. -/
def IsDeep (L A : ℝ) : Prop := 0 ≤ A ∧ A < L / 4 ∧ ∀ R, deriv (forget L) R * A < 1

/-- The derivative of a blend along a curve. -/
theorem hasDerivAt_blend (L : ℝ) {f a : ℝ → ℝ} {f' a' t : ℝ} (hf : HasDerivAt f f' t)
    (ha : HasDerivAt a a' t) : HasDerivAt (fun s => blend L (f s) (a s))
      ((1 - deriv (forget L) (f t) * a t) * f' + (1 - forget L (f t)) * a') t := by
  have hχ : HasDerivAt (fun s => forget L (f s)) (deriv (forget L) (f t) * f') t :=
    ((contDiff_forget L).differentiable (by simp) _).hasDerivAt.comp t hf
  exact (hf.add ((hχ.const_sub 1).mul ha)).congr_deriv (by ring)

/-- A blend increases strictly along a curve along which both functions increase, the base
strictly where it is high. -/
theorem deriv_blend_pos (hL : 0 < L) (hA : IsDeep L A) {f' a' : ℝ} (hf : 0 ≤ f') (ha : 0 < a')
    (hhigh : -3 * L / 4 < R → 0 < f') :
    0 < (1 - deriv (forget L) R * A) * f' + (1 - forget L R) * a' := by
  have h1 : 0 ≤ 1 - forget L R := sub_nonneg.2 (smoothTransition.le_one _)
  rcases h1.eq_or_lt with h | h
  · have hR : -3 * L / 4 < R := by
      by_contra! hR
      rw [forget_eq_zero hL hR] at h
      norm_num at h
    rw [← h]
    simpa using mul_pos (sub_pos.2 (hA.2.2 R)) (hhigh hR)
  · have := mul_nonneg (sub_pos.2 (hA.2.2 R)).le hf
    have := mul_pos h ha
    linarith

/-- For every bound there is a depth which makes all smaller values deep. -/
theorem exists_isDeep (B : ℝ) : ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∀ A, 0 ≤ A → A ≤ B → IsDeep L A := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).continuousOn
  refine ⟨4 * |B| + 2 * |B| * |C| + 1, fun L hL A hA hAB => ?_⟩
  have hBL : 0 < L := by
    have : 0 ≤ |B| * |C| := by positivity
    linarith [abs_nonneg B]
  refine ⟨hA, ?_, fun R => ?_⟩
  · have : 0 ≤ |B| * |C| := by positivity
    linarith [le_abs_self B]
  have hd : HasDerivAt (forget L) (deriv smoothTransition (2 * R / L + 3 / 2) * (2 * 1 / L)) R :=
    ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp R
      ((((hasDerivAt_id' R).const_mul 2).div_const L).add_const (3 / 2))
  rw [hd.deriv]
  set v := 2 * R / L + 3 / 2
  have hv : deriv smoothTransition v ≤ |C| := by
    by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
    · exact ((le_abs_self _).trans (hC v hv)).trans (le_abs_self C)
    · rcases not_and_or.1 hv with h | h
      · have : IsLocalMin smoothTransition v := Eventually.of_forall fun w => by
          rw [smoothTransition.zero_of_nonpos (not_le.1 h).le]
          exact smoothTransition.nonneg w
        exact this.deriv_eq_zero.trans_le (abs_nonneg C)
      · have : IsLocalMax smoothTransition v := Eventually.of_forall fun w => by
          rw [smoothTransition.one_of_one_le (not_le.1 h).le]
          exact smoothTransition.le_one w
        exact this.deriv_eq_zero.trans_le (abs_nonneg C)
  have hle : deriv smoothTransition v * A ≤ |C| * |B| := mul_le_mul hv
    (hAB.trans (le_abs_self B)) hA (abs_nonneg C)
  rw [show deriv smoothTransition v * (2 * 1 / L) * A = 2 * (deriv smoothTransition v * A) / L by
    ring, div_lt_one hBL]
  linarith [abs_nonneg B, mul_comm |C| |B|]

end HandleCalculus.Site

end
