/-
The translations of the strip as automorphisms of the closed unit disk.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.UnitInterval

/-!
# The automorphisms of the disk that fix `i` and `-i`

For a real number `c` with `|c| < 1` the map `z ↦ (z - i c) / (1 + i c z)` is an automorphism of
the closed unit disk that fixes `i` and `-i` and preserves each of the two boundary arcs between
them.  In the coordinates of the strip `[0, 1] × ℝ`, with which the disk without `±i` is
identified, these maps are the translations in the direction of `ℝ`.

## Main definitions and results

* `HeegaardFloer.diskTranslationFun c z`: the complex number `(z - i c) / (1 + i c z)`.
* `HeegaardFloer.diskTranslation c hc`: the map `z ↦ (z - i c) / (1 + i c z)` of the closed unit
  disk into itself.
* `HeegaardFloer.diskTranslation_zero`, `HeegaardFloer.diskTranslation_comp`,
  `HeegaardFloer.diskTranslation_neg_comp`: the maps form a group, with the law
  `(c, d) ↦ (c + d) / (1 + c d)`.
* `HeegaardFloer.arg_diskTranslationFun`: the maps preserve the argument of
  `i (1 + i z) / (1 - i z)`, which is `π` times the first coordinate of the strip.
* `HeegaardFloer.continuous_diskTranslation_mul`: the maps for `t c`, `0 ≤ t ≤ 1`, join the
  identity to the map for `c`.
-/

open Complex Metric

namespace HeegaardFloer

/-- The map `z ↦ (z - i c) / (1 + i c z)` of the complex plane. -/
noncomputable def diskTranslationFun (c : ℝ) (z : ℂ) : ℂ :=
  (z - I * c) / (1 + I * c * z)

/-- The difference of the squared moduli of the denominator and of the numerator of
`z ↦ (z - i c) / (1 + i c z)`. -/
theorem normSq_one_add_sub_normSq_sub (c : ℝ) (z : ℂ) :
    normSq (1 + I * c * z) - normSq (z - I * c) = (1 - c ^ 2) * (1 - normSq z) := by
  simp only [normSq_apply, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_zero, mul_im, one_mul, zero_add, add_im, one_im, sub_re, sub_im]
  ring

/-- The denominator of `z ↦ (z - i c) / (1 + i c z)` does not vanish on the closed unit disk. -/
theorem one_add_I_mul_ne_zero {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + I * c * z ≠ 0 := by
  intro h
  have h1 : ‖I * (c : ℂ) * z‖ = 1 := by
    rw [show I * (c : ℂ) * z = -1 by linear_combination h]
    simp
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at h1
  have hc0 : 0 ≤ |c| := abs_nonneg c
  nlinarith [norm_nonneg z]

/-- The map `z ↦ (z - i c) / (1 + i c z)` sends the closed unit disk into itself. -/
theorem norm_diskTranslationFun_le {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖diskTranslationFun c z‖ ≤ 1 := by
  have hne := one_add_I_mul_ne_zero hc hz
  rw [diskTranslationFun, norm_div, div_le_one (norm_pos_iff.2 hne)]
  have hc2 : c ^ 2 < 1 := by
    have := abs_lt.1 hc
    nlinarith
  have hz2 : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h := normSq_one_add_sub_normSq_sub c z
  have h' : normSq (z - I * c) ≤ normSq (1 + I * c * z) := by
    nlinarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h'
  exact le_of_sq_le_sq h' (norm_nonneg _)

/-- The map `z ↦ (z - i c) / (1 + i c z)` sends the open unit disk into itself. -/
theorem norm_diskTranslationFun_lt {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskTranslationFun c z‖ < 1 := by
  have hne := one_add_I_mul_ne_zero hc hz.le
  rw [diskTranslationFun, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have hc2 : c ^ 2 < 1 := by
    have := abs_lt.1 hc
    nlinarith
  have hz2 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h := normSq_one_add_sub_normSq_sub c z
  have h' : normSq (z - I * c) < normSq (1 + I * c * z) := by
    nlinarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h'
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h'

/-- The map `z ↦ (z - i c) / (1 + i c z)` sends the unit circle into itself. -/
theorem norm_diskTranslationFun_eq {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖diskTranslationFun c z‖ = 1 := by
  have hne := one_add_I_mul_ne_zero hc hz.le
  rw [diskTranslationFun, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  have h := normSq_one_add_sub_normSq_sub c z
  rw [normSq_eq_norm_sq z, hz] at h
  have h' : normSq (z - I * c) = normSq (1 + I * c * z) := by linarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- The real part of the image of `z` under `z ↦ (z - i c) / (1 + i c z)` is a non-negative
multiple of the real part of `z`. -/
theorem re_diskTranslationFun (c : ℝ) (z : ℂ) :
    (diskTranslationFun c z).re = (1 - c ^ 2) / normSq (1 + I * c * z) * z.re := by
  rw [diskTranslationFun, div_re]
  simp only [normSq_apply, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_zero, mul_im, one_mul, zero_add, add_im, one_im, sub_re, sub_im]
  ring

/-- The map `z ↦ (z - i c) / (1 + i c z)` fixes `i`. -/
theorem diskTranslationFun_I {c : ℝ} (hc : |c| < 1) : diskTranslationFun c I = I := by
  have h1 : (1 : ℂ) - c ≠ 0 := by
    have := (abs_lt.1 hc).2
    exact_mod_cast sub_ne_zero.2 this.ne'
  rw [diskTranslationFun, div_eq_iff (by
    rw [show 1 + I * (c : ℂ) * I = 1 - c by linear_combination (c : ℂ) * I_mul_I]
    exact h1)]
  linear_combination (-(c : ℂ)) * I * I_mul_I

/-- The map `z ↦ (z - i c) / (1 + i c z)` fixes `-i`. -/
theorem diskTranslationFun_neg_I {c : ℝ} (hc : |c| < 1) : diskTranslationFun c (-I) = -I := by
  have h1 : (1 : ℂ) + c ≠ 0 := by
    have := (abs_lt.1 hc).1
    have h2 : (1 : ℝ) + c ≠ 0 := by linarith
    exact_mod_cast h2
  rw [diskTranslationFun, div_eq_iff (by
    rw [show 1 + I * (c : ℂ) * -I = 1 + c by linear_combination (-(c : ℂ)) * I_mul_I]
    exact h1)]
  linear_combination (-(c : ℂ)) * I * I_mul_I

/-- The map for `c = 0` is the identity. -/
theorem diskTranslationFun_zero (z : ℂ) : diskTranslationFun 0 z = z := by
  simp [diskTranslationFun]

/-- The bound `|(c + d) / (1 + c d)| < 1` for `|c| < 1` and `|d| < 1`. -/
theorem abs_add_div_one_add_mul_lt {c d : ℝ} (hc : |c| < 1) (hd : |d| < 1) :
    |(c + d) / (1 + c * d)| < 1 := by
  have h1 := abs_lt.1 hc
  have h2 := abs_lt.1 hd
  have hpos : 0 < 1 + c * d := by nlinarith
  rw [abs_lt, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> nlinarith

/-- The composite of the maps for `c` and `d` is the map for `(c + d) / (1 + c d)`. -/
theorem diskTranslationFun_comp {c d : ℝ} (hc : |c| < 1) (hd : |d| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskTranslationFun c (diskTranslationFun d z) =
      diskTranslationFun ((c + d) / (1 + c * d)) z := by
  have hD := one_add_I_mul_ne_zero hd hz
  have hB := one_add_I_mul_ne_zero hc (norm_diskTranslationFun_le hd hz)
  have hcd : (1 : ℝ) + c * d ≠ 0 := by
    have := abs_lt.1 hc
    have := abs_lt.1 hd
    nlinarith
  have hcd' : (1 : ℂ) + c * d ≠ 0 := by exact_mod_cast hcd
  have hTD : diskTranslationFun d z * (1 + I * d * z) = z - I * d := by
    rw [diskTranslationFun, div_mul_cancel₀ _ hD]
  generalize diskTranslationFun d z = T at hB hTD ⊢
  have hE : (1 : ℂ) + c * d + I * (c + d) * z ≠ 0 := by
    have key : (1 + I * c * T) * (1 + I * d * z) = 1 + c * d + I * (c + d) * z := by
      linear_combination (I * c) * hTD - (c * d : ℂ) * I_mul_I
    rw [← key]
    exact mul_ne_zero hB hD
  have hR : diskTranslationFun ((c + d) / (1 + c * d)) z =
      ((1 + c * d) * z - I * (c + d)) / (1 + c * d + I * (c + d) * z) := by
    have hden := one_add_I_mul_ne_zero (abs_add_div_one_add_mul_lt hc hd) hz
    rw [diskTranslationFun, div_eq_div_iff hden hE]
    push_cast
    field_simp
  rw [hR, diskTranslationFun, div_eq_div_iff hB hE]
  apply mul_right_cancel₀ hD
  linear_combination (1 + c * d + I * (c + d) * z - I * c * ((1 + c * d) * z - I * (c + d))) * hTD
    + (-(I * c * d * (c + d) * (1 + z ^ 2))) * I_mul_I

/-- The automorphism `z ↦ (z - i c) / (1 + i c z)` of the closed unit disk, for a real number
`c` with `|c| < 1`. -/
noncomputable def diskTranslation (c : ℝ) (hc : |c| < 1) :
    C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨diskTranslationFun c z, by
    rw [mem_closedBall_zero_iff]
    exact norm_diskTranslationFun_le hc (mem_closedBall_zero_iff.1 z.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold diskTranslationFun
    exact Continuous.div (by fun_prop) (by fun_prop) fun z =>
      one_add_I_mul_ne_zero hc (mem_closedBall_zero_iff.1 z.2)

@[simp]
theorem coe_diskTranslation (c : ℝ) (hc : |c| < 1) (z : closedBall (0 : ℂ) 1) :
    (diskTranslation c hc z : ℂ) = diskTranslationFun c z :=
  rfl

/-- The map for `c` sends `z` to the one point `z'` of the closed disk with
`z' (1 + i c z) = z - i c`. -/
theorem eq_diskTranslation_iff {c : ℝ} (hc : |c| < 1) (z z' : closedBall (0 : ℂ) 1) :
    z' = diskTranslation c hc z ↔ (z' : ℂ) * (1 + I * c * z) = z - I * c := by
  have hne := one_add_I_mul_ne_zero hc (mem_closedBall_zero_iff.1 z.2)
  rw [Subtype.ext_iff, coe_diskTranslation, diskTranslationFun, eq_div_iff hne]

/-- The map for `c = 0` is the identity of the closed disk. -/
theorem diskTranslation_zero (z : closedBall (0 : ℂ) 1) :
    diskTranslation 0 (by simp) z = z :=
  Subtype.ext (by simp [diskTranslationFun_zero])

/-- The composite of the maps for `c` and `d` is the map for `(c + d) / (1 + c d)`. -/
theorem diskTranslation_comp {c d : ℝ} (hc : |c| < 1) (hd : |d| < 1)
    (z : closedBall (0 : ℂ) 1) :
    diskTranslation c hc (diskTranslation d hd z) =
      diskTranslation ((c + d) / (1 + c * d)) (abs_add_div_one_add_mul_lt hc hd) z :=
  Subtype.ext (by
    simp only [coe_diskTranslation]
    exact diskTranslationFun_comp hc hd (mem_closedBall_zero_iff.1 z.2))

/-- The map for `-c` is inverse to the map for `c`. -/
theorem diskTranslation_neg_comp {c : ℝ} (hc : |c| < 1) (z : closedBall (0 : ℂ) 1) :
    diskTranslation c hc (diskTranslation (-c) (by rwa [abs_neg]) z) = z :=
  Subtype.ext (by
    simp only [coe_diskTranslation]
    rw [diskTranslationFun_comp hc (by rwa [abs_neg]) (mem_closedBall_zero_iff.1 z.2)]
    simp [diskTranslationFun_zero])

/-- The maps for `c` and `d` are different when `c ≠ d`: they differ at the centre. -/
theorem diskTranslation_injective {c d : ℝ} (hc : |c| < 1) (hd : |d| < 1)
    (h : diskTranslation c hc = diskTranslation d hd) : c = d := by
  have h0 := congrArg (fun τ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) =>
    ((τ ⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) : ℂ)) h
  simp only [coe_diskTranslation, diskTranslationFun] at h0
  have := congrArg Complex.im h0
  simpa using this

/-- For `0 ≤ t ≤ 1` and `|c| < 1` the product `t c` has absolute value less than one. -/
theorem abs_unitInterval_mul_lt {c : ℝ} (hc : |c| < 1) (t : unitInterval) : |(t : ℝ) * c| < 1 := by
  rw [abs_mul, abs_of_nonneg t.2.1]
  have := t.2.2
  have := abs_nonneg c
  nlinarith

/-- The maps for `t c`, `0 ≤ t ≤ 1`, depend continuously on `t` and the point of the disk. -/
theorem continuous_diskTranslation_mul {c : ℝ} (hc : |c| < 1) :
    Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 =>
      diskTranslation (p.1 * c) (abs_unitInterval_mul_lt hc p.1) p.2 := by
  refine Continuous.subtype_mk ?_ _
  unfold diskTranslationFun
  exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
    one_add_I_mul_ne_zero (abs_unitInterval_mul_lt hc p.1) (mem_closedBall_zero_iff.1 p.2.2)

/-- The argument of `i (1 + i z) / (1 - i z)`, which is `π` times the first coordinate of the
point of the strip `[0, 1] × ℝ` corresponding to `z`, is unchanged by the maps
`z ↦ (z - i c) / (1 + i c z)`: in the coordinates of the strip they are the translations in the
direction of `ℝ`. -/
theorem arg_diskTranslationFun {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    arg (I * (1 + I * diskTranslationFun c z) / (1 - I * diskTranslationFun c z)) =
      arg (I * (1 + I * z) / (1 - I * z)) := by
  have hD := one_add_I_mul_ne_zero hc hz
  have hc1 := abs_lt.1 hc
  have hpos : 0 < (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  have h1c : (1 : ℂ) - c ≠ 0 := by
    have : (1 : ℝ) - c ≠ 0 := by linarith
    exact_mod_cast this
  have hTD : diskTranslationFun c z * (1 + I * c * z) = z - I * c := by
    rw [diskTranslationFun, div_mul_cancel₀ _ hD]
  have hnum : (1 + I * diskTranslationFun c z) * (1 + I * c * z) = (1 + c) * (1 + I * z) := by
    linear_combination I * hTD - (c : ℂ) * I_mul_I
  have hden : (1 - I * diskTranslationFun c z) * (1 + I * c * z) = (1 - c) * (1 - I * z) := by
    linear_combination (-I) * hTD + (c : ℂ) * I_mul_I
  have key : I * (1 + I * diskTranslationFun c z) / (1 - I * diskTranslationFun c z) =
      (((1 + c) / (1 - c) : ℝ) : ℂ) * (I * (1 + I * z) / (1 - I * z)) := by
    rw [eq_div_of_mul_eq hD hnum, eq_div_of_mul_eq hD hden]
    push_cast
    by_cases hz1 : 1 - I * z = 0
    · simp [hz1]
    · field_simp
  rw [key, arg_real_mul _ hpos]

end HeegaardFloer
