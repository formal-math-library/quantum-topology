/-
Periodic functions supported in short windows of a system of closed curves.
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Windows of a system of curves

A system of closed curves of period `1` is changed near a double point inside two short windows,
one on each branch.  A window is given by the index of its curve, its centre and its step, so
that the coordinate `x` in it stands for the parameter `centre + step * x`.  This file makes
smooth periodic functions out of functions of the coordinates with support in `|x| < 4`.

## Main definitions and results

* `Goldman.Windows n`: two windows.
* `Goldman.Windows.IsSeparated`: they are short and disjoint for `|x| ≤ 5`.
* `Goldman.Windows.lift`: the periodic functions, with `Goldman.Windows.lift_of_mem` and
  `Goldman.Windows.lift_of_forall_not_mem` for their values.
* `Goldman.cutoff`: a cut-off, `1` for `|x| ≤ 3` and `0` for `|x| ≥ 7/2`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Goldman

/-- The cut-off of a window: `1` for `|x| ≤ 3` and `0` for `|x| ≥ 7/2`. -/
def cutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((49 / 4 - x * x) / (13 / 4))

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const _)

/-- The cut-off has values in `[0, 1]`. -/
theorem cutoff_mem_Icc (x : ℝ) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is `1` on `[-3, 3]`. -/
theorem cutoff_eq_one {x : ℝ} (hx : |x| ≤ 3) : cutoff x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [sq_abs x, abs_nonneg x]

/-- The cut-off vanishes for `|x| ≥ 7/2`. -/
theorem cutoff_eq_zero {x : ℝ} (hx : 7 / 2 ≤ |x|) : cutoff x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  nlinarith [sq_abs x, abs_nonneg x]

/-- Two windows on a system of `n` closed curves, each given by its curve, its centre and its
step. -/
structure Windows (n : ℕ) where
  /-- The curve of a window. -/
  idx : Fin 2 → Fin n
  /-- The centre of a window. -/
  time : Fin 2 → ℝ
  /-- The step of a window. -/
  step : Fin 2 → ℝ

namespace Windows

variable {n : ℕ} (W : Windows n)

/-- The parameter `t` of the curve `i` has the coordinate `x` in the window `k`. -/
def Mem (k : Fin 2) (x : ℝ) (i : Fin n) (t : ℝ) : Prop :=
  SameParam (W.idx k) (W.time k + W.step k * x) i t

/-- The windows are short, and disjoint for coordinates in `[-5, 5]`. -/
structure IsSeparated : Prop where
  /-- The steps are not zero. -/
  step_ne_zero : ∀ k, W.step k ≠ 0
  /-- The windows are short. -/
  small : ∀ k, 5 * |W.step k| < 1 / 4
  /-- The windows are disjoint. -/
  disjoint : ∀ x y, |x| ≤ 5 → |y| ≤ 5 →
    ¬ SameParam (W.idx 0) (W.time 0 + W.step 0 * x) (W.idx 1) (W.time 1 + W.step 1 * y)

variable {W}

/-- The window and the coordinate of a parameter are unique. -/
theorem IsSeparated.unique (h : W.IsSeparated) {k l : Fin 2} {x y : ℝ} {i : Fin n} {t : ℝ}
    (hx : |x| ≤ 5) (hy : |y| ≤ 5) (hk : W.Mem k x i t) (hl : W.Mem l y i t) : k = l ∧ x = y := by
  have hkl : SameParam (W.idx k) (W.time k + W.step k * x) (W.idx l) (W.time l + W.step l * y) :=
    hk.trans hl.symm
  have heq : k = l := by
    fin_cases k <;> fin_cases l
    · rfl
    · exact absurd hkl (h.disjoint x y hx hy)
    · exact absurd hkl.symm (h.disjoint y x hy hx)
    · rfl
  subst heq
  obtain ⟨-, m, hm⟩ := hkl
  have hm' : (m : ℝ) = W.step k * (y - x) := by linarith
  have hlt : |(m : ℝ)| < 1 := by
    rw [hm', abs_mul]
    have h1 : |y - x| ≤ 10 := by linarith [abs_sub y x]
    nlinarith [h.small k, abs_nonneg (W.step k), abs_nonneg (y - x)]
  have hm0 : m = 0 := by
    rw [← Int.cast_abs] at hlt
    have : |m| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.1 this
  refine ⟨rfl, ?_⟩
  rw [hm0, Int.cast_zero] at hm'
  rcases mul_eq_zero.1 hm'.symm with h0 | h0
  · exact absurd h0 (h.step_ne_zero k)
  · linarith

variable (W) in
/-- The periodic function on the curves which is `f k` in the coordinate of the window `k` and
vanishes outside the windows. -/
def lift (f : Fin 2 → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ k, if W.idx k = i then f k ((t - W.time k - round (t - W.time k)) / W.step k) else 0

/-- The lifted functions have period one. -/
theorem periodic_lift (f : Fin 2 → ℝ → ℝ) (i : Fin n) : Function.Periodic (W.lift f i) 1 := by
  intro t
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : round (t + 1 - W.time k) = round (t - W.time k) + 1 := by
    rw [show t + 1 - W.time k = t - W.time k + ((1 : ℤ) : ℝ) by push_cast; ring,
      round_add_intCast]
  rw [h1]
  push_cast
  ring_nf

/-- A single term of a lifted function is smooth. -/
theorem IsSeparated.contDiff_term (h : W.IsSeparated) (k : Fin 2) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, 4 ≤ |x| → f x = 0) :
    ContDiff ℝ ∞ fun t => f ((t - W.time k - round (t - W.time k)) / W.step k) := by
  refine Skein.contDiff_glue_round (c := fun t => t - W.time k)
    (f := fun m t => f ((t - W.time k - (m : ℤ)) / W.step k)) (by fun_prop)
    (fun m => hf.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)) ?_
  intro m t ht
  have hev : ∀ᶠ z in 𝓝 t, |z - W.time k - (m + 1 / 2)| < 1 / 4 := by
    have hc : ContinuousAt (fun z => |z - W.time k - (m + 1 / 2)|) t := by fun_prop
    refine hc.eventually_lt continuousAt_const ?_
    rw [ht]
    norm_num
  filter_upwards [hev] with z hz
  rw [abs_lt] at hz
  have hzero : ∀ d : ℝ, 1 / 4 ≤ |d| → f (d / W.step k) = 0 := by
    intro d hd
    refine h0 _ ?_
    rw [abs_div, le_div_iff₀ (abs_pos.2 (h.step_ne_zero k))]
    linarith [h.small k, abs_nonneg (W.step k)]
  rw [hzero _ (by rw [le_abs]; left; linarith [hz.1]),
    hzero _ (by rw [le_abs]; right; push_cast; linarith [hz.2])]

/-- The lifted functions are smooth. -/
theorem IsSeparated.contDiff_lift (h : W.IsSeparated) {f : Fin 2 → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (h0 : ∀ k x, 4 ≤ |x| → f k x = 0) (i : Fin n) :
    ContDiff ℝ ∞ (W.lift f i) := by
  refine ContDiff.sum fun k _ => ?_
  by_cases hi : W.idx k = i
  · simp only [if_pos hi]
    exact h.contDiff_term k (hf k) (h0 k)
  · simp only [if_neg hi]
    exact contDiff_const

/-- The value of a lifted function in a window. -/
theorem IsSeparated.lift_of_mem (h : W.IsSeparated) {f : Fin 2 → ℝ → ℝ}
    (h0 : ∀ k x, 4 ≤ |x| → f k x = 0) {k : Fin 2} {x : ℝ} {i : Fin n} {t : ℝ} (hx : |x| ≤ 5)
    (hk : W.Mem k x i t) : W.lift f i t = f k x := by
  rw [lift, Finset.sum_eq_single k]
  · obtain ⟨hi, m, hm⟩ := hk
    rw [if_pos hi]
    have hr : round (t - W.time k) = m := by
      refine Skein.round_eq_of_abs_sub_lt ?_
      rw [hm, show W.time k + W.step k * x + m - W.time k - m = W.step k * x by ring, abs_mul]
      nlinarith [h.small k, abs_nonneg (W.step k), abs_nonneg x]
    rw [hr, hm]
    congr 1
    field_simp [h.step_ne_zero k]
    ring
  · intro l _ hlk
    split_ifs with hi
    · refine h0 l _ ?_
      by_contra hlt
      push Not at hlt
      set y := (t - W.time l - round (t - W.time l)) / W.step l with hy
      have hl : W.Mem l y i t := by
        refine ⟨hi, round (t - W.time l), ?_⟩
        rw [hy, mul_div_cancel₀ _ (h.step_ne_zero l)]
        ring
      exact hlk (h.unique hx (by linarith) hk hl).1.symm
    · rfl
  · exact fun hk' => absurd (Finset.mem_univ k) hk'

/-- A lifted function vanishes outside the windows. -/
theorem IsSeparated.lift_of_forall_not_mem (h : W.IsSeparated) {f : Fin 2 → ℝ → ℝ}
    (h0 : ∀ k x, 4 ≤ |x| → f k x = 0) {i : Fin n} {t : ℝ}
    (hno : ∀ k x, |x| < 4 → ¬ W.Mem k x i t) : W.lift f i t = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hi
  · refine h0 k _ ?_
    by_contra hlt
    push Not at hlt
    refine hno k _ hlt ⟨hi, round (t - W.time k), ?_⟩
    rw [mul_div_cancel₀ _ (h.step_ne_zero k)]
    ring
  · rfl

/-- A lifted function is not zero only in the windows. -/
theorem IsSeparated.exists_mem_of_lift_ne_zero (h : W.IsSeparated) {f : Fin 2 → ℝ → ℝ}
    (h0 : ∀ k x, 4 ≤ |x| → f k x = 0) {i : Fin n} {t : ℝ} (hne : W.lift f i t ≠ 0) :
    ∃ k x, |x| < 4 ∧ W.Mem k x i t ∧ f k x ≠ 0 := by
  by_contra hno
  push Not at hno
  by_cases hmem : ∃ k x, |x| < 4 ∧ W.Mem k x i t
  · obtain ⟨k, x, hx, hk⟩ := hmem
    exact hne (by rw [h.lift_of_mem h0 (by linarith) hk]; exact hno k x hx hk)
  · push Not at hmem
    exact hne (h.lift_of_forall_not_mem h0 hmem)

end Windows

end Goldman
