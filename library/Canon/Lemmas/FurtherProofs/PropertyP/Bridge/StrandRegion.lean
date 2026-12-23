/-
The complement of two straight strands is exhausted by handlebodies of genus two.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The complement of two strands

In the product of the line and the plane there are the two strands over `i` and `-i`.  Their
complement is exhausted by the regions where a function is positive, which are products of an
interval and a disc with two holes, with rounded corners.

## Main definitions

* `FurtherProofs.PropertyP.strandHeight c`: the function, for small `c`.

## Main results

* `FurtherProofs.PropertyP.exists_strandHeight_pos`: the regions exhaust the complement.
* `FurtherProofs.PropertyP.fderiv_strandHeight_ne_zero`: zero is a regular value.
* `FurtherProofs.PropertyP.isCompact_le_strandHeight`: the regions are bounded.
-/

open scoped ComplexConjugate ContDiff
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square of half the thickness of the region over a point of the plane. -/
def strandProfile (c : ℝ) (z : ℂ) : ℝ :=
  c⁻¹ * ((c⁻¹ - ‖z‖ ^ 2) * ((‖z - I‖ ^ 2 - c) * (‖z + I‖ ^ 2 - c)))

/-- A function which is positive in the region. -/
def strandHeight (c : ℝ) (p : ℝ × ℂ) : ℝ := strandProfile c p.2 - p.1 ^ 2

/-- The region is symmetric. -/
theorem strandHeight_reflect (c : ℝ) (p : ℝ × ℂ) :
    strandHeight c (p.1, -conj p.2) = strandHeight c p := by
  have h1 : ‖-conj p.2 - I‖ = ‖p.2 - I‖ := by
    rw [← norm_neg, ← norm_conj (p.2 - I), map_sub, conj_I]
    congr 1
    ring
  have h2 : ‖-conj p.2 + I‖ = ‖p.2 + I‖ := by
    rw [← norm_neg, ← norm_conj (p.2 + I), map_add, conj_I]
    congr 1
    ring
  rw [strandHeight, strandHeight, strandProfile, strandProfile, h1, h2, norm_neg, norm_conj]

theorem contDiff_strandProfile (c : ℝ) : ContDiff ℝ ∞ (strandProfile c) :=
  contDiff_const.mul ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).mul
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).mul
      (((contDiff_id.add contDiff_const).norm_sq ℝ).sub contDiff_const)))

theorem contDiff_strandHeight (c : ℝ) : ContDiff ℝ ∞ (strandHeight c) :=
  ((contDiff_strandProfile c).comp contDiff_snd).sub (contDiff_fst.pow 2)

/-- The regions exhaust the complement of the strands. -/
theorem exists_strandHeight_pos {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hK' : ∀ p ∈ K, p.2 ≠ I ∧ p.2 ≠ -I) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 16 ∧ ∀ p ∈ K, 0 < strandHeight c p := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨d, hd, hdK⟩ := hK.exists_forall_le' (a := 0)
    (f := fun p : ℝ × ℂ => min (‖p.2 - I‖ ^ 2) (‖p.2 + I‖ ^ 2)) (by fun_prop) fun p hp =>
      lt_min (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hK' p hp).1)) 2)
        (pow_pos (norm_pos_iff.2 fun h => (hK' p hp).2 (eq_neg_of_add_eq_zero_left h)) 2)
  have hR1 : 0 < R ^ 2 + 1 := by positivity
  let c := min (min (1 / 16) (d / 2)) (min (R ^ 2 + 1)⁻¹ ((d / 2) ^ 2 / (R ^ 2 + 1)))
  have hc : 0 < c := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity)
    (by positivity))
  have hc1 : c ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc2 : R ^ 2 + 1 ≤ c⁻¹ :=
    (le_inv_comm₀ hR1 hc).2 ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : R ^ 2 + 1 ≤ c⁻¹ * (d / 2) ^ 2 := by
    have h1 : c ≤ (d / 2) ^ 2 / (R ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hR1] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  refine ⟨c, hc, (min_le_left _ _).trans (min_le_left _ _), fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 (hdK p hp)
  have h3 : p.1 ^ 2 ≤ R ^ 2 := sq_le_sq.2 (((norm_fst_le p).trans (hR p hp)).trans (le_abs_self R))
  have h4 : ‖p.2‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le p).trans (hR p hp)) 2
  have h5 : (d / 2) ^ 2 ≤ (‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h6 : (d / 2) ^ 2 ≤ (c⁻¹ - ‖p.2‖ ^ 2) * ((‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c)) :=
    h5.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h5) (by linarith))
  have h7 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hc).le
  rw [strandHeight, strandProfile]
  linarith

/-- The derivative of the function. -/
theorem fderiv_strandHeight_apply (c : ℝ) (p v : ℝ × ℂ) : fderiv ℝ (strandHeight c) p v =
    c⁻¹ * (-(2 * inner ℝ p.2 v.2) * ((‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c)) +
      (c⁻¹ - ‖p.2‖ ^ 2) * (2 * inner ℝ (p.2 - I) v.2 * (‖p.2 + I‖ ^ 2 - c) +
        (‖p.2 - I‖ ^ 2 - c) * (2 * inner ℝ (p.2 + I) v.2))) - 2 * p.1 * v.1 := by
  have h0 : HasFDerivAt (fun p : ℝ × ℂ => p.2) (.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have h1 := (((h0.norm_sq.const_sub c⁻¹).mul (((h0.sub_const I).norm_sq.sub_const c).mul
    ((h0.add_const I).norm_sq.sub_const c))).const_mul c⁻¹).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2)
  have h2 : HasFDerivAt (strandHeight c) _ p := h1
  rw [h2.fderiv]
  simp
  ring

theorem two_le_norm_sub_I_add_norm_add_I (z : ℂ) : 2 ≤ ‖z - I‖ + ‖z + I‖ := by
  have h1 := norm_sub_le (z + I) (z - I)
  have h2 : ‖z + I - (z - I)‖ = 2 := by
    rw [show z + I - (z - I) = 2 * I by ring, norm_mul, norm_I, mul_one, Complex.norm_two]
  linarith

section Profile

variable {c : ℝ} {z : ℂ}

theorem strandProfile_neg (c : ℝ) (z : ℂ) : strandProfile c (-z) = strandProfile c z := by
  rw [strandProfile, strandProfile, norm_neg, ← norm_neg (-z - I), ← norm_neg (-z + I)]
  ring_nf

theorem strandProfile_pos (hc : 0 < c) (h : ‖z‖ ^ 2 < c⁻¹) (h1 : c < ‖z - I‖ ^ 2)
    (h2 : c < ‖z + I‖ ^ 2) : 0 < strandProfile c z :=
  mul_pos (inv_pos.2 hc) (mul_pos (sub_pos.2 h) (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)))

/-- The region lies over a disc without two small discs. -/
theorem lt_of_strandProfile_pos (hc : 0 < c) (hc' : c ≤ 1 / 16) (h : 0 < strandProfile c z) :
    ‖z‖ ^ 2 < c⁻¹ ∧ c < ‖z - I‖ ^ 2 ∧ c < ‖z + I‖ ^ 2 := by
  have h1 := pos_of_mul_pos_right h (inv_pos.2 hc).le
  have h2 : (16 : ℝ) ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    linarith
  have h3 := two_le_norm_sub_I_add_norm_add_I z
  have h4 : ‖z‖ ≤ ‖z - I‖ + 1 := by simpa using norm_le_norm_sub_add z I
  have h5 : ‖z‖ ≤ ‖z + I‖ + 1 := by simpa using norm_sub_le (z + I) I
  have h6 := norm_nonneg (z - I)
  have h7 := norm_nonneg (z + I)
  have h8 := norm_nonneg z
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨h9, h10⟩ | ⟨h9, h10⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h10 with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · exact ⟨sub_pos.1 h9, sub_pos.1 h11, sub_pos.1 h12⟩
    · have h13 : ‖z - I‖ < 1 := by nlinarith
      have h14 : ‖z + I‖ < 1 := by nlinarith
      linarith
  · have h11 : 4 ≤ ‖z‖ := by nlinarith
    have h12 : 0 < ‖z - I‖ ^ 2 - c := by nlinarith
    have h13 : 0 < ‖z + I‖ ^ 2 - c := by nlinarith
    exact absurd h10 (mul_pos h12 h13).not_gt

/-- The strands are not in the closure of the region. -/
theorem ne_I_of_strandProfile_nonneg (hc : 0 < c) (hc' : c ≤ 1 / 16) (h : 0 ≤ strandProfile c z) :
    z ≠ I ∧ z ≠ -I := by
  have h1 : strandProfile c I < 0 := by
    have h2 : 16 ≤ c⁻¹ := (le_inv_comm₀ (by norm_num) hc).2 (by linarith)
    have h3 : ‖I + I‖ = 2 := by rw [← two_mul, norm_mul, norm_I, Complex.norm_two, mul_one]
    rw [strandProfile, sub_self, norm_zero, norm_I, h3]
    exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith)
      (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · exact h1.not_ge h
  · exact h1.not_ge (h.trans_eq (strandProfile_neg c I))

end Profile

variable {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16)
include hc hc'

/-- **Zero is a regular value.** -/
theorem fderiv_strandHeight_ne_zero {p : ℝ × ℂ} (hp : strandHeight c p = 0) :
    fderiv ℝ (strandHeight c) p ≠ 0 := fun h0 => by
  have h1 := fun v => (fderiv_strandHeight_apply c p v).symm.trans
    (DFunLike.congr_fun h0 v)
  simp only [zero_apply] at h1
  have h2 : p.1 = 0 := by simpa using h1 (1, 0)
  have hc1 : 16 ≤ c⁻¹ := (le_inv_comm₀ (by norm_num) hc).2 (by linarith)
  have h3 := two_le_norm_sub_I_add_norm_add_I p.2
  have h4 : ‖p.2‖ ≤ ‖p.2 - I‖ + 1 := by simpa using norm_le_norm_sub_add p.2 I
  have h5 : ‖p.2‖ ≤ ‖p.2 + I‖ + 1 := by simpa using norm_sub_le (p.2 + I) I
  have h6 := norm_nonneg (p.2 - I)
  have h7 := norm_nonneg (p.2 + I)
  rw [strandHeight, strandProfile, h2, zero_pow two_ne_zero, sub_zero, mul_eq_zero,
    or_iff_right (inv_pos.2 hc).ne', mul_eq_zero, mul_eq_zero] at hp
  rcases hp with h | h | h
  · have h8 : 4 ≤ ‖p.2‖ := by nlinarith [norm_nonneg p.2]
    have h9 := h1 (0, p.2)
    rw [h, h2, real_inner_self_eq_norm_sq] at h9
    have h10 : 0 < ‖p.2 - I‖ ^ 2 - c := by nlinarith
    have h11 : 0 < ‖p.2 + I‖ ^ 2 - c := by nlinarith
    have h12 : 0 < c⁻¹ * (2 * ‖p.2‖ ^ 2 * ((‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c))) := by
      positivity
    linarith
  · have h8 : ‖p.2 - I‖ ≤ 1 / 4 := by nlinarith
    have h9 := h1 (0, p.2 - I)
    rw [h, h2, real_inner_self_eq_norm_sq] at h9
    have h10 : 0 < c⁻¹ - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    have h11 : 0 < ‖p.2 + I‖ ^ 2 - c := by nlinarith
    have h12 : ‖p.2 - I‖ ^ 2 = c := by linarith
    have h13 : 0 < c⁻¹ * ((c⁻¹ - ‖p.2‖ ^ 2) * (2 * c * (‖p.2 + I‖ ^ 2 - c))) := by positivity
    rw [h12] at h9
    linarith
  · have h8 : ‖p.2 + I‖ ≤ 1 / 4 := by nlinarith
    have h9 := h1 (0, p.2 + I)
    rw [h, h2, real_inner_self_eq_norm_sq] at h9
    have h10 : 0 < c⁻¹ - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    have h11 : 0 < ‖p.2 - I‖ ^ 2 - c := by nlinarith
    have h12 : ‖p.2 + I‖ ^ 2 = c := by linarith
    have h13 : 0 < c⁻¹ * ((c⁻¹ - ‖p.2‖ ^ 2) * ((‖p.2 - I‖ ^ 2 - c) * (2 * c))) := by positivity
    rw [h12] at h9
    linarith

/-- The regions are bounded. -/
theorem isCompact_le_strandHeight : IsCompact {p | -1 ≤ strandHeight c p} := by
  have hc1 : 16 ≤ c⁻¹ := (le_inv_comm₀ (by norm_num) hc).2 (by linarith)
  have h1 : ∀ p, -1 ≤ strandHeight c p → ‖p.2‖ ≤ c⁻¹ := fun p hp => by
    by_contra! h2
    have h3 : ‖p.2‖ ≤ ‖p.2 - I‖ + 1 := by simpa using norm_le_norm_sub_add p.2 I
    have h4 : ‖p.2‖ ≤ ‖p.2 + I‖ + 1 := by simpa using norm_sub_le (p.2 + I) I
    have h5 : 1 ≤ ‖p.2 - I‖ ^ 2 - c := by nlinarith
    have h6 : 1 ≤ ‖p.2 + I‖ ^ 2 - c := by nlinarith
    have h7 : 1 ≤ (‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c) := one_le_mul_of_one_le_of_one_le h5 h6
    have h8 : c⁻¹ - ‖p.2‖ ^ 2 ≤ -1 := by nlinarith
    have h9 : (c⁻¹ - ‖p.2‖ ^ 2) * ((‖p.2 - I‖ ^ 2 - c) * (‖p.2 + I‖ ^ 2 - c)) ≤ -1 := by nlinarith
    rw [strandHeight, strandProfile] at hp
    nlinarith [sq_nonneg p.1]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) c⁻¹).bddAbove_image
    (contDiff_strandProfile c).continuous.continuousOn
  refine ((isCompact_closedBall (0 : ℝ) (|M| + 1)).prod
    (isCompact_closedBall (0 : ℂ) c⁻¹)).of_isClosed_subset
      (isClosed_le continuous_const (contDiff_strandHeight c).continuous) fun p hp => ?_
  have h2 : p.2 ∈ Metric.closedBall (0 : ℂ) c⁻¹ := mem_closedBall_zero_iff.2 (h1 p hp)
  refine ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq ?_ (by positivity)), h2⟩
  have h3 : strandProfile c p.2 ≤ M := hM ⟨_, h2, rfl⟩
  have h4 : -1 ≤ strandProfile c p.2 - p.1 ^ 2 := hp
  nlinarith [le_abs_self M, abs_nonneg M]

end FurtherProofs.PropertyP
