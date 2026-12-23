/-
The profile of the saddle: a smooth family of functions whose level curves split an ellipse into
two ovals.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# The profile of the saddle

The saddle is the surface `x₂ = 0`, `x₀² = γ x₁ t` of `ℝ³ × ℝ` for the profile

`γ q t = (4 - q²) / 16 * (1 - 16 / 15 * σ t * κ q * (1 - q²))`,

where `κ` is a smooth bump, `1` for `|q| ≤ 1 / 2` and `0` for `|q| ≥ 3 / 4`, and `σ` is a smooth
function of the time, `0` up to `1 / 4`, `1` from `5 / 8` on, equal to `11 / 16 + t / 2` between
`7 / 16` and `9 / 16`, below `15 / 16` before the time `1 / 2` and above it afterwards.

Up to the time `1 / 4` the level `x₀² = γ x₁ t` is the ellipse `16 x₀² + x₁² = 4`.  Before the
time `1 / 2` the profile is positive on `[-1, 1]`; after it, it is negative exactly between its
two zeros `± √(1 - 15 / (16 σ t))` there.  The only point where the profile and its derivative
in `q` both vanish is `q = 0` at the time `1 / 2`, and there the derivative in `t` is negative.

## Main definitions

* `Knot.saddleBump`, `Knot.saddleTime`: the functions `κ` and `σ`.
* `Knot.saddleProfile`: the profile `γ`.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

/-! ### The bump -/

/-- The bump `κ` of the saddle: `1` for `|q| ≤ 1 / 2` and `0` for `|q| ≥ 3 / 4`. -/
def saddleBump (q : ℝ) : ℝ := 1 - smoothStep (1 / 4) (9 / 16) (q ^ 2)

theorem contDiff_saddleBump : ContDiff ℝ ∞ saddleBump := by
  unfold saddleBump
  have h : ContDiff ℝ ∞ fun q : ℝ => smoothStep (1 / 4) (9 / 16) (q ^ 2) :=
    (contDiff_smoothStep _ _).comp (by fun_prop)
  fun_prop

theorem saddleBump_of_sq_le {q : ℝ} (h : q ^ 2 ≤ 1 / 4) : saddleBump q = 1 := by
  rw [saddleBump, smoothStep_of_le (by norm_num) h]
  ring

theorem saddleBump_of_le_sq {q : ℝ} (h : 9 / 16 ≤ q ^ 2) : saddleBump q = 0 := by
  rw [saddleBump, smoothStep_of_ge (by norm_num) h]
  ring

theorem saddleBump_nonneg (q : ℝ) : 0 ≤ saddleBump q := by
  have := smoothStep_le_one (1 / 4) (9 / 16) (q ^ 2)
  unfold saddleBump
  linarith

theorem saddleBump_le_one (q : ℝ) : saddleBump q ≤ 1 := by
  have := smoothStep_nonneg (1 / 4) (9 / 16) (q ^ 2)
  unfold saddleBump
  linarith

/-! ### The time -/

/-- The function `σ` of the time of the saddle: `0` up to `1 / 4`, `1` from `5 / 8` on, and
`11 / 16 + t / 2` between `7 / 16` and `9 / 16`. -/
def saddleTime (t : ℝ) : ℝ :=
  (11 / 16 + t / 2) * smoothStep (1 / 4) (7 / 16) t * (1 - smoothStep (9 / 16) (5 / 8) t) +
    smoothStep (9 / 16) (5 / 8) t

theorem contDiff_saddleTime : ContDiff ℝ ∞ saddleTime := by
  unfold saddleTime
  have h1 := contDiff_smoothStep (1 / 4) (7 / 16)
  have h2 := contDiff_smoothStep (9 / 16) (5 / 8)
  fun_prop

theorem saddleTime_of_le {t : ℝ} (h : t ≤ 1 / 4) : saddleTime t = 0 := by
  rw [saddleTime, smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (by linarith : t ≤ 9 / 16)]
  ring

theorem saddleTime_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : saddleTime t = 1 := by
  rw [saddleTime, smoothStep_of_ge (by norm_num) h]
  ring

theorem saddleTime_of_mem {t : ℝ} (h1 : 7 / 16 ≤ t) (h2 : t ≤ 9 / 16) :
    saddleTime t = 11 / 16 + t / 2 := by
  rw [saddleTime, smoothStep_of_ge (by norm_num) h1, smoothStep_of_le (by norm_num) h2]
  ring

theorem saddleTime_lt {t : ℝ} (h : t < 1 / 2) : saddleTime t < 15 / 16 := by
  rcases le_or_gt t (1 / 4) with h4 | h4
  · rw [saddleTime_of_le h4]
    norm_num
  · have hl0 := smoothStep_nonneg (1 / 4) (7 / 16) t
    have hl1 := smoothStep_le_one (1 / 4) (7 / 16) t
    rw [saddleTime, smoothStep_of_le (by norm_num) (by linarith : t ≤ 9 / 16)]
    nlinarith

theorem saddleTime_gt {t : ℝ} (h : 1 / 2 < t) : 15 / 16 < saddleTime t := by
  rcases le_or_gt (5 / 8) t with h8 | h8
  · rw [saddleTime_of_ge h8]
    norm_num
  · have hr0 := smoothStep_nonneg (9 / 16) (5 / 8) t
    have hr1 := smoothStep_le_one (9 / 16) (5 / 8) t
    rw [saddleTime, smoothStep_of_ge (by norm_num) (by linarith : 7 / 16 ≤ t)]
    nlinarith

theorem saddleTime_half : saddleTime (1 / 2) = 15 / 16 := by
  rw [saddleTime_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem saddleTime_eq_iff {t : ℝ} : saddleTime t = 15 / 16 ↔ t = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
    · exact absurd h (saddleTime_lt h1).ne
    · exact h1
    · exact absurd h (saddleTime_gt h1).ne'
  · rintro rfl
    exact saddleTime_half

theorem saddleTime_nonneg (t : ℝ) : 0 ≤ saddleTime t := by
  rcases le_or_gt t (1 / 4) with h4 | h4
  · rw [saddleTime_of_le h4]
  · have hl0 := smoothStep_nonneg (1 / 4) (7 / 16) t
    have hr0 := smoothStep_nonneg (9 / 16) (5 / 8) t
    have hr1 := smoothStep_le_one (9 / 16) (5 / 8) t
    unfold saddleTime
    have h1 : 0 ≤ (11 / 16 + t / 2) * smoothStep (1 / 4) (7 / 16) t :=
      mul_nonneg (by linarith) hl0
    nlinarith

theorem saddleTime_le_one (t : ℝ) : saddleTime t ≤ 1 := by
  rcases le_or_gt (5 / 8) t with h8 | h8
  · rw [saddleTime_of_ge h8]
  · rcases le_or_gt t (1 / 4) with h4 | h4
    · rw [saddleTime_of_le h4]
      norm_num
    · have hl0 := smoothStep_nonneg (1 / 4) (7 / 16) t
      have hl1 := smoothStep_le_one (1 / 4) (7 / 16) t
      have hr0 := smoothStep_nonneg (9 / 16) (5 / 8) t
      have hr1 := smoothStep_le_one (9 / 16) (5 / 8) t
      unfold saddleTime
      have h1 : (11 / 16 + t / 2) * smoothStep (1 / 4) (7 / 16) t ≤ 1 := by nlinarith
      have h2 : 0 ≤ (11 / 16 + t / 2) * smoothStep (1 / 4) (7 / 16) t :=
        mul_nonneg (by linarith) hl0
      nlinarith

/-! ### The profile -/

/-- The profile `γ` of the saddle: the square of the first coordinate of the points of the saddle
with second coordinate `q` at the time `t`. -/
def saddleProfile (q t : ℝ) : ℝ :=
  (4 - q ^ 2) / 16 * (1 - 16 / 15 * saddleTime t * saddleBump q * (1 - q ^ 2))

theorem contDiff_saddleProfile : ContDiff ℝ ∞ fun x : ℝ × ℝ => saddleProfile x.1 x.2 := by
  unfold saddleProfile
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => saddleTime x.2 := contDiff_saddleTime.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => saddleBump x.1 := contDiff_saddleBump.comp contDiff_fst
  fun_prop

/-- Up to the time `1 / 4` the level of the profile is that of the ellipse. -/
theorem saddleProfile_of_le (q : ℝ) {t : ℝ} (h : t ≤ 1 / 4) :
    saddleProfile q t = (4 - q ^ 2) / 16 := by
  rw [saddleProfile, saddleTime_of_le h]
  ring

/-- From the time `5 / 8` on the profile does not depend on the time. -/
theorem saddleProfile_of_ge (q : ℝ) {t : ℝ} (h : 5 / 8 ≤ t) :
    saddleProfile q t = (4 - q ^ 2) / 16 * (1 - 16 / 15 * saddleBump q * (1 - q ^ 2)) := by
  rw [saddleProfile, saddleTime_of_ge h]
  ring

/-- Where the bump is `1` the profile is a polynomial in `q`. -/
theorem saddleProfile_of_sq_le {q : ℝ} (h : q ^ 2 ≤ 1 / 4) (t : ℝ) :
    saddleProfile q t = (4 - q ^ 2) / 16 * (1 - 16 / 15 * saddleTime t * (1 - q ^ 2)) := by
  rw [saddleProfile, saddleBump_of_sq_le h]
  ring

/-- Where the bump is `0` the profile is that of the ellipse. -/
theorem saddleProfile_of_le_sq {q : ℝ} (h : 9 / 16 ≤ q ^ 2) (t : ℝ) :
    saddleProfile q t = (4 - q ^ 2) / 16 := by
  rw [saddleProfile, saddleBump_of_le_sq h]
  ring

/-- The second factor of the profile is positive outside the region where the bump is `1`. -/
theorem saddleProfile_factor_pos {q : ℝ} (h : 1 / 4 < q ^ 2) (t : ℝ) :
    0 < 1 - 16 / 15 * saddleTime t * saddleBump q * (1 - q ^ 2) := by
  have hs0 := saddleTime_nonneg t
  have hs1 := saddleTime_le_one t
  have hb0 := saddleBump_nonneg q
  have hb1 := saddleBump_le_one q
  have hsb : saddleTime t * saddleBump q ≤ 1 := by nlinarith
  have hsb0 : 0 ≤ saddleTime t * saddleBump q := mul_nonneg hs0 hb0
  rcases le_or_gt 1 (q ^ 2) with h1 | h1
  · nlinarith
  · nlinarith

/-- The profile is less than `1` on the square. -/
theorem saddleProfile_lt_one {q : ℝ} (hq : q ^ 2 ≤ 1) (t : ℝ) : saddleProfile q t < 1 := by
  have hs0 := saddleTime_nonneg t
  have hb0 := saddleBump_nonneg q
  have hsb0 : 0 ≤ saddleTime t * saddleBump q := mul_nonneg hs0 hb0
  have h1 : 0 ≤ saddleTime t * saddleBump q * (1 - q ^ 2) := mul_nonneg hsb0 (by linarith)
  unfold saddleProfile
  nlinarith [sq_nonneg q]

/-- Before the time `1 / 2` the profile is positive on the square. -/
theorem saddleProfile_pos {q t : ℝ} (hq : q ^ 2 ≤ 1) (ht : t < 1 / 2) :
    0 < saddleProfile q t := by
  have hs0 := saddleTime_nonneg t
  have hs1 := saddleTime_lt ht
  have hb0 := saddleBump_nonneg q
  have hb1 := saddleBump_le_one q
  have hsb : saddleTime t * saddleBump q < 15 / 16 := by nlinarith
  have hsb0 : 0 ≤ saddleTime t * saddleBump q := mul_nonneg hs0 hb0
  have h1 : saddleTime t * saddleBump q * (1 - q ^ 2) < 15 / 16 := by nlinarith [sq_nonneg q]
  unfold saddleProfile
  exact mul_pos (by linarith) (by linarith)

/-- The zeros of the profile: the ends `q = ± 2` of the ellipse, and, from the time `1 / 2` on,
the points of the region `q² ≤ 1 / 16` with `16 / 15 * σ t * (1 - q²) = 1`. -/
theorem saddleProfile_eq_zero_iff {q t : ℝ} :
    saddleProfile q t = 0 ↔
      q ^ 2 = 4 ∨ (q ^ 2 ≤ 1 / 16 ∧ 16 / 15 * saddleTime t * (1 - q ^ 2) = 1) := by
  have hs0 := saddleTime_nonneg t
  have hs1 := saddleTime_le_one t
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · left
      linarith
    · right
      have hq : q ^ 2 ≤ 1 / 4 := by
        by_contra hcon
        have := saddleProfile_factor_pos (not_le.1 hcon) t
        linarith
      rw [saddleBump_of_sq_le hq] at h1
      refine ⟨?_, by linarith⟩
      nlinarith
  · rintro (h | ⟨h1, h2⟩)
    · rw [saddleProfile, h]
      ring
    · rw [saddleProfile_of_sq_le (by linarith)]
      have : 1 - 16 / 15 * saddleTime t * (1 - q ^ 2) = 0 := by linarith
      rw [this, mul_zero]

/-- After the time `1 / 2`, in the region where the bump is `1`, the sign of the profile is that
of `q² - (1 - 15 / (16 σ t))`. -/
theorem saddleProfile_sign {q t : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    saddleProfile q t = (4 - q ^ 2) / 16 * (16 / 15 * saddleTime t) *
      (q ^ 2 - (1 - 15 / (16 * saddleTime t))) ∨ saddleTime t = 0 := by
  rcases eq_or_ne (saddleTime t) 0 with h | h
  · exact Or.inr h
  · left
    rw [saddleProfile_of_sq_le hq]
    field_simp
    ring

/-! ### The zeros of the profile after the time `1 / 2` -/

/-- The square of the zeros of the profile on the square after the time `1 / 2`. -/
def saddleZeroSq (t : ℝ) : ℝ := 1 - 15 / (16 * saddleTime t)

theorem saddleZeroSq_pos {t : ℝ} (ht : 1 / 2 < t) : 0 < saddleZeroSq t := by
  have h := saddleTime_gt ht
  have h16 : 0 < 16 * saddleTime t := by linarith
  rw [saddleZeroSq, sub_pos, div_lt_one h16]
  linarith

theorem saddleZeroSq_le {t : ℝ} (ht : 1 / 2 < t) : saddleZeroSq t ≤ 1 / 16 := by
  have h := saddleTime_gt ht
  have h1 := saddleTime_le_one t
  have h16 : 0 < 16 * saddleTime t := by linarith
  rw [saddleZeroSq, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h16]
  linarith

/-- After the time `1 / 2` the profile is negative on the square exactly where
`q² < 1 - 15 / (16 σ t)`. -/
theorem saddleProfile_neg_iff {q t : ℝ} (hq : q ^ 2 ≤ 1) (ht : 1 / 2 < t) :
    saddleProfile q t < 0 ↔ q ^ 2 < saddleZeroSq t := by
  have hs := saddleTime_gt ht
  have hz := saddleZeroSq_le ht
  rcases le_or_gt (q ^ 2) (1 / 4) with h4 | h4
  · rcases saddleProfile_sign (t := t) h4 with h | h
    · rw [h]
      have hpos : 0 < (4 - q ^ 2) / 16 * (16 / 15 * saddleTime t) :=
        mul_pos (by linarith) (by linarith)
      constructor
      · intro hneg
        have : q ^ 2 - (1 - 15 / (16 * saddleTime t)) < 0 := by
          by_contra hcon
          have := mul_nonneg hpos.le (not_lt.1 hcon)
          linarith
        rw [saddleZeroSq]
        linarith
      · intro hlt
        rw [saddleZeroSq] at hlt
        exact mul_neg_of_pos_of_neg hpos (by linarith)
    · linarith
  · have h1 := saddleProfile_factor_pos h4 t
    have h2 : 0 < saddleProfile q t := mul_pos (by linarith) h1
    constructor
    · intro h
      linarith
    · intro h
      linarith

/-- After the time `1 / 2` the profile vanishes on the square exactly where
`q² = 1 - 15 / (16 σ t)`. -/
theorem saddleProfile_eq_zero_iff_sq {q t : ℝ} (hq : q ^ 2 ≤ 1) (ht : 1 / 2 < t) :
    saddleProfile q t = 0 ↔ q ^ 2 = saddleZeroSq t := by
  have hs := saddleTime_gt ht
  have hz := saddleZeroSq_le ht
  rcases le_or_gt (q ^ 2) (1 / 4) with h4 | h4
  · rcases saddleProfile_sign (t := t) h4 with h | h
    · rw [h]
      have hpos : 0 < (4 - q ^ 2) / 16 * (16 / 15 * saddleTime t) :=
        mul_pos (by linarith) (by linarith)
      rw [mul_eq_zero, saddleZeroSq]
      constructor
      · rintro (h0 | h0)
        · linarith
        · linarith
      · intro h0
        right
        linarith
    · linarith
  · have h1 := saddleProfile_factor_pos h4 t
    have h2 : 0 < saddleProfile q t := mul_pos (by linarith) h1
    constructor
    · intro h
      linarith
    · intro h
      linarith

/-- After the time `1 / 2` the profile is negative on the square exactly between two of its
points, its only zeros there. -/
theorem exists_saddleProfile_zeros {t : ℝ} (ht : 1 / 2 < t) :
    ∃ q₁ q₂ : ℝ, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧ ∀ q ∈ Set.Icc (-1 : ℝ) 1,
      (saddleProfile q t < 0 ↔ q₁ < q ∧ q < q₂) ∧ (saddleProfile q t = 0 ↔ q = q₁ ∨ q = q₂) := by
  have hz0 := saddleZeroSq_pos ht
  have hz1 := saddleZeroSq_le ht
  have hs : 0 < Real.sqrt (saddleZeroSq t) := Real.sqrt_pos.2 hz0
  have hs2 : Real.sqrt (saddleZeroSq t) ^ 2 = saddleZeroSq t := Real.sq_sqrt hz0.le
  have hs1 : Real.sqrt (saddleZeroSq t) < 1 := by nlinarith
  refine ⟨-Real.sqrt (saddleZeroSq t), Real.sqrt (saddleZeroSq t), by linarith, by linarith, hs1,
    fun q hq => ?_⟩
  have hq2 : q ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
  rw [saddleProfile_neg_iff hq2 ht, saddleProfile_eq_zero_iff_sq hq2 ht]
  constructor
  · constructor
    · intro h
      rw [← hs2] at h
      exact abs_lt.1 (abs_lt_of_sq_lt_sq h hs.le)
    · rintro ⟨h1, h2⟩
      rw [← hs2]
      exact sq_lt_sq' h1 h2
  · constructor
    · intro h
      rw [← hs2] at h
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 h).symm
    · rintro (rfl | rfl)
      · rw [neg_sq, hs2]
      · exact hs2

/-! ### The derivatives of the profile -/

/-- The derivative of the profile in `q` where the bump is `1`. -/
theorem hasDerivAt_saddleProfile_fst {q : ℝ} (hq : q ^ 2 < 1 / 4) (t : ℝ) :
    HasDerivAt (fun q' => saddleProfile q' t)
      (-q / 8 * (1 - 16 / 15 * saddleTime t * (1 - q ^ 2)) +
        (4 - q ^ 2) / 16 * (16 / 15 * saddleTime t * (2 * q))) q := by
  have hev : (fun q' => saddleProfile q' t) =ᶠ[𝓝 q]
      fun q' => (4 - q' ^ 2) / 16 * (1 - 16 / 15 * saddleTime t * (1 - q' ^ 2)) := by
    have ho : IsOpen {q' : ℝ | q' ^ 2 < 1 / 4} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hq] with q' hq'
    exact saddleProfile_of_sq_le (le_of_lt hq') t
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  have h1 : HasDerivAt (fun q' : ℝ => (4 - q' ^ 2) / 16) (-q / 8) q :=
    ((hsq.const_sub 4).div_const 16).congr_deriv (by ring)
  have h2 : HasDerivAt (fun q' : ℝ => 1 - 16 / 15 * saddleTime t * (1 - q' ^ 2))
      (16 / 15 * saddleTime t * (2 * q)) q :=
    (((hsq.const_sub 1).const_mul (16 / 15 * saddleTime t)).const_sub 1).congr_deriv (by ring)
  exact h1.mul h2

/-- The derivative of the profile in `q` where the bump is `0`. -/
theorem hasDerivAt_saddleProfile_fst_of_lt_sq {q : ℝ} (hq : 9 / 16 < q ^ 2) (t : ℝ) :
    HasDerivAt (fun q' => saddleProfile q' t) (-q / 8) q := by
  have hev : (fun q' => saddleProfile q' t) =ᶠ[𝓝 q] fun q' => (4 - q' ^ 2) / 16 := by
    have ho : IsOpen {q' : ℝ | 9 / 16 < q' ^ 2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hq] with q' hq'
    exact saddleProfile_of_le_sq (le_of_lt hq') t
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  exact ((hsq.const_sub 4).div_const 16).congr_deriv (by ring)

/-- The derivative of the profile in the time between the times `7 / 16` and `9 / 16`. -/
theorem hasDerivAt_saddleProfile_snd (q : ℝ) {t : ℝ} (h1 : 7 / 16 < t) (h2 : t < 9 / 16) :
    HasDerivAt (fun t' => saddleProfile q t')
      (-((4 - q ^ 2) / 16 * (8 / 15 * saddleBump q * (1 - q ^ 2)))) t := by
  have hev : (fun t' => saddleProfile q t') =ᶠ[𝓝 t] fun t' =>
      (4 - q ^ 2) / 16 * (1 - 16 / 15 * (11 / 16 + t' / 2) * saddleBump q * (1 - q ^ 2)) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with t' ht'
    rw [saddleProfile, saddleTime_of_mem ht'.1.le ht'.2.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have ht : HasDerivAt (fun t' : ℝ => 11 / 16 + t' / 2) (1 / 2) t :=
    ((hasDerivAt_id' t).div_const 2).const_add (11 / 16)
  exact (((((ht.const_mul (16 / 15)).mul_const (saddleBump q)).mul_const
    (1 - q ^ 2)).const_sub 1).const_mul ((4 - q ^ 2) / 16)).congr_deriv (by ring)

/-- The profile is regular but at one point: if the profile and its derivative in `q` both vanish
then `q = 0` and the time is `1 / 2`. -/
theorem saddleProfile_regular {q t : ℝ} (h0 : saddleProfile q t = 0)
    (hd : deriv (fun q' => saddleProfile q' t) q = 0) : q = 0 ∧ t = 1 / 2 := by
  rcases saddleProfile_eq_zero_iff.1 h0 with h | ⟨h1, h2⟩
  · rw [(hasDerivAt_saddleProfile_fst_of_lt_sq (by linarith) t).deriv] at hd
    have hq : q = 0 := by linarith
    rw [hq] at h
    norm_num at h
  · rw [(hasDerivAt_saddleProfile_fst (by linarith) t).deriv] at hd
    have h3 : 1 - 16 / 15 * saddleTime t * (1 - q ^ 2) = 0 := by linarith
    rw [h3, mul_zero, zero_add] at hd
    have hs : saddleTime t ≠ 0 := by
      rintro hs
      rw [hs] at h2
      norm_num at h2
    have hq : q = 0 := by
      rcases mul_eq_zero.1 hd with h4 | h4
      · nlinarith
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd (by linarith [mul_eq_zero.1 h5]) hs
        · linarith
    refine ⟨hq, saddleTime_eq_iff.1 ?_⟩
    rw [hq] at h2
    linarith

end Knot
