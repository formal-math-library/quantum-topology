/-
A stretching of the half plane and its lift to the double covering of joins.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The half planes under the branched covering

The lower half plane is stretched onto the upper one, so that the stretching is a translation near
the branch point.  It lifts to the double coverings of joins, and the lift exchanges the sheets in
the quarter with positive real part.

## Main results

* `FurtherProofs.InstantonKnot.Join.exists_halfClock`: an increasing function of the negative line
  onto the positive one.
* `FurtherProofs.InstantonKnot.Join.exists_halfLift`: the stretching and its lift.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- An increasing function of the negative line onto the positive one which is a translation near
`-1`, and is given far out and near zero. -/
theorem exists_halfClock (c : ℝ) : ∃ τ : ℝ → ℝ, (∀ a < 0, ContDiffAt ℝ ∞ τ a ∧ 0 < deriv τ a) ∧
    τ '' Iio 0 = Ioi 0 ∧ (∀ᶠ a in 𝓝 (-1), τ a = a + 2) ∧ ∃ r, 0 ≤ r ∧
      (∀ p, p < -r → τ (p - c) = (1 - p)⁻¹ / 2) ∧ ∀ p, r < p → τ (-(1 + p)⁻¹ / 2) = p + c := by
  -- the negative inverse of the function is smooth on the line
  obtain ⟨σ, hσ, hσd, ⟨A, hA⟩, h1, h0⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ a, 0 < deriv σ a) ∧
      (∃ A, ∀ a ≤ A, σ a = 2 * a + (2 * c - 2)) ∧ (∀ᶠ a in 𝓝 (-1), σ a = -(a + 2)⁻¹) ∧
        ∀ᶠ a in 𝓝 0, σ a = 2 * a / (1 - 2 * (c - 1) * a) := by
    have hd0 : HasDerivAt (fun a : ℝ => -(a + 2)⁻¹) 1 (-1) := by
      have h := (((hasDerivAt_id (-1 : ℝ)).add_const 2).fun_inv (by norm_num)).fun_neg
      exact h.congr_deriv (by norm_num)
    have hd1 : HasDerivAt (fun a : ℝ => 2 * a / (1 - 2 * (c - 1) * a)) 2 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_div
        (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (c - 1))).const_sub 1) (by norm_num)
      exact h.congr_deriv (by norm_num)
    have hc0 : ∀ᶠ a : ℝ in 𝓝 (-1), ContDiffAt ℝ ∞ (fun a : ℝ => -(a + 2)⁻¹) a := by
      filter_upwards [eventually_gt_nhds (show (-2 : ℝ) < -1 by norm_num)] with a ha
      exact ((contDiffAt_id.add contDiffAt_const).inv (by simp; linarith)).neg
    have hc1 : ∀ᶠ a : ℝ in 𝓝 0,
        ContDiffAt ℝ ∞ (fun a : ℝ => 2 * a / (1 - 2 * (c - 1) * a)) a := by
      have h : ContinuousAt (fun a : ℝ => 1 - 2 * (c - 1) * a) 0 := by fun_prop
      filter_upwards [h.eventually_ne (show 1 - 2 * (c - 1) * 0 ≠ 0 by norm_num)] with a ha
      exact ContDiffAt.div (by fun_prop) (by fun_prop) ha
    obtain ⟨g, hg, hgd, hg1, hg0⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
      (t₀ := -1) (t₁ := 0) (by norm_num) hc0 hc1 (by norm_num)
      (by rw [hd0.deriv]; norm_num) (by rw [hd1.deriv]; norm_num)
    have hl (b : ℝ) {m : ℝ} (hm : 0 < m) (a : ℝ) : 0 < deriv (fun a => m * a + b) a := by
      have h : HasDerivAt (fun a => m * a + b) m a := by
        simpa using ((hasDerivAt_id a).const_mul m).add_const b
      rwa [h.deriv]
    have hls (m b : ℝ) : ContDiff ℝ ∞ fun a => m * a + b := by fun_prop
    obtain ⟨f, hf, hfd, hf1, hf2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
      (lt_add_one (-2 * |c| - 4)) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
      (hls 2 (2 * c - 2)).contDiffOn (hls 1 (-1)).contDiffOn
      (fun t _ => hl _ two_pos t) (fun t _ => hl _ one_pos t)
      fun t ht => by linarith [ht.2, le_abs_self c]
    have h1 : ∀ᶠ t in 𝓝 (-1), t - 1 < g t :=
      (continuousAt_id.sub continuousAt_const).eventually_lt hg.continuous.continuousAt
        (by rw [hg1.self_of_nhds]; norm_num)
    obtain ⟨ε, hε, hε1⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨d, hd, hdε, hd1⟩ : ∃ d, 0 < d ∧ d < ε ∧ d ≤ 1 :=
      ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, (min_le_left _ _).trans_lt (half_lt_self hε),
        min_le_right _ _⟩
    obtain ⟨σ, hσ, hσd, hσ1, hσ2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
      (a := -1 - d) (b := -1 - d / 2) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) hf.contDiffOn hg.contDiffOn (fun t _ => hfd t) (fun t _ => hgd t)
      fun t ht => by
        rw [hf2 t (by linarith [ht.1, abs_nonneg c]), one_mul]
        refine (hε1 ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
    refine ⟨σ, hσ, hσd, ⟨-2 * |c| - 4, fun a ha => ?_⟩, ?_, ?_⟩
    · rw [hσ1 a (by linarith [abs_nonneg c]), hf1 a ha]
    · filter_upwards [hg1, eventually_gt_nhds (show -1 - d / 2 < -1 by linarith)] with a ha ha'
      rw [hσ2 a ha'.le, ha]
    · filter_upwards [hg0, eventually_gt_nhds (show -1 - d / 2 < 0 by linarith)] with a ha ha'
      rw [hσ2 a ha'.le, ha]
  have hm := strictMono_of_deriv_pos hσd
  have h00 : σ 0 = 0 := by rw [h0.self_of_nhds]; norm_num
  have hneg {a : ℝ} (ha : a < 0) : σ a < 0 := (hm ha).trans_eq h00
  refine ⟨fun a => -(σ a)⁻¹, fun a ha => ⟨?_, ?_⟩, Subset.antisymm ?_ fun b hb => ?_, ?_, ?_⟩
  · exact (hσ.contDiffAt.inv (hneg ha).ne).neg
  · rw [((hσ.differentiable (by simp) a).hasDerivAt.fun_inv (hneg ha).ne).fun_neg.deriv, neg_div,
      neg_neg]
    exact div_pos (hσd a) (sq_pos_of_neg (hneg ha))
  · exact image_subset_iff.2 fun a ha => neg_pos.2 (inv_lt_zero.2 (hneg ha))
  · have hb' : -b⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hb)
    obtain ⟨a, ha⟩ := mem_range_of_exists_le_of_exists_ge hσ.continuous
      ⟨min A (-b⁻¹ / 2 - c + 1), by
        rw [hA _ (min_le_left _ _)]
        linarith [min_le_right A (-b⁻¹ / 2 - c + 1)]⟩ ⟨0, hb'.le.trans_eq h00.symm⟩
    refine ⟨a, hm.lt_iff_lt.1 (ha.trans_lt (hb'.trans_eq h00.symm)), ?_⟩
    simp only [ha, inv_neg, inv_inv, neg_neg]
  · filter_upwards [h1] with a ha
    rw [ha, inv_neg, inv_inv, neg_neg]
  · obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h0
    have hδ' := inv_pos.2 hδ
    refine ⟨|A| + |c| + δ⁻¹, by positivity, fun p hp => ?_, fun p hp => ?_⟩
    · have h3 := hA (p - c) (by linarith [neg_abs_le A, neg_abs_le c])
      simp only [h3]
      rw [show 2 * (p - c) + (2 * c - 2) = -((1 - p) * 2) by ring, inv_neg, neg_neg, mul_inv,
        div_eq_mul_inv]
    · have h3 : 0 < 1 + p := by linarith [abs_nonneg A, abs_nonneg c]
      have h4 : (1 + p)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ (by linarith [abs_nonneg A, abs_nonneg c])
      have h5 := @h2 (-(1 + p)⁻¹ / 2) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [inv_pos.2 h3])
      simp only [h5]
      field_simp
      ring

open Complex

/-- A point over `I * ζ` from roots of `2 * (ζ + 1)` and `2 * (ζ - 1)`. -/
theorem fold_of_roots {A B ζ : ℂ} (hA : A ^ 2 = 2 * (ζ + 1)) (hB : B ^ 2 = 2 * (ζ - 1)) :
    (I * (A + B) ^ 2 / 4)⁻¹ = -(I * (A - B) ^ 2 / 4) ∧ I * (A + B) ^ 2 / 4 ≠ 0 ∧
      fold (I * (A + B) ^ 2 / 4) = I * ζ := by
  have h1 : (A + B) * (A - B) = 4 := by linear_combination hA - hB
  have h2 : I * (A + B) ^ 2 / 4 * -(I * (A - B) ^ 2 / 4) = 1 := by
    linear_combination ((A + B) * (A - B) + 4) / 16 * h1 -
      (A + B) ^ 2 * (A - B) ^ 2 / 16 * I_sq
  have h3 := inv_eq_of_mul_eq_one_right h2
  refine ⟨h3, left_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [fold, h3]
  linear_combination I / 4 * (hA + hB)

/-- The side of the unit circle on which this point lies. -/
theorem norm_of_roots {A B ζ : ℂ} (hA : A ^ 2 = 2 * (ζ + 1)) (hB : B ^ 2 = 2 * (ζ - 1))
    (h0 : 0 < A.re) : (B.re < 0 → ‖I * (A + B) ^ 2 / 4‖ < 1) ∧
      (0 < B.re → 1 < ‖I * (A + B) ^ 2 / 4‖) := by
  set V := (A + B) / 2
  have h1 : V * ((A - B) / 2) = 1 := by linear_combination (hA - hB) / 4
  have h2 := inv_eq_of_mul_eq_one_right h1
  have hV : 0 < normSq V := normSq_pos.2 (left_ne_zero_of_mul_eq_one h1)
  have h3 : A.re = V.re * (1 + (normSq V)⁻¹) := by
    have h4 : A = V + V⁻¹ := by rw [h2]; ring
    rw [h4, add_re, inv_re]
    ring
  have h4 : B.re = V.re * (1 - (normSq V)⁻¹) := by
    have h4 : B = V - V⁻¹ := by rw [h2]; ring
    rw [h4, sub_re, inv_re]
    ring
  have h5 : ‖I * (A + B) ^ 2 / 4‖ = normSq V := by
    rw [show I * (A + B) ^ 2 / 4 = I * V ^ 2 by ring, norm_mul, norm_I, one_mul, norm_pow,
      normSq_eq_norm_sq]
  have h6 : 0 < V.re := by
    rw [h3] at h0
    exact (pos_iff_pos_of_mul_pos h0).2 (by positivity)
  rw [h4, h5]
  constructor <;> intro h
  · have h7 : 1 - (normSq V)⁻¹ < 0 := not_le.1 fun h7 => h.not_ge (mul_nonneg h6.le h7)
    rwa [sub_neg, one_lt_inv₀ hV] at h7
  · rwa [mul_pos_iff_of_pos_left h6, sub_pos, inv_lt_one₀ hV] at h

/-- Two roots of numbers with the same imaginary part, which are not far apart, lie in the same
half plane. -/
theorem re_neg_of_re_neg {p q : ℂ} (hp : p.re < 0) (h : p.re * p.im = q.re * q.im)
    (h' : 0 < p.re * q.re + p.im * q.im) : q.re < 0 := by
  refine not_le.1 fun hq => ?_
  have h1 : 0 < p.im * q.im := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hp.le hq]
  have h2 : p.re * p.im ^ 2 = q.re * (p.im * q.im) := by linear_combination p.im * h
  have h3 : p.im ≠ 0 := left_ne_zero_of_mul h1.ne'
  have h4 := mul_neg_of_neg_of_pos hp (show 0 < p.im ^ 2 by positivity)
  linarith [mul_nonneg hq h1.le]

/-- The stretched half plane, in a turned coordinate. -/
def turned (τ : ℝ → ℝ) (z : ℂ) : ℂ := τ z.im - z.re * I

/-- A root over the stretched half plane. -/
def outerRoot (τ : ℝ → ℝ) (z : ℂ) : ℂ := (2 * (turned τ z + 1)) ^ (2⁻¹ : ℂ)

/-- The ratio of the distances to the branch points. -/
def turnRatio (τ : ℝ → ℝ) (z : ℂ) : ℂ := 1 + (z.im + 2 - τ z.im : ℝ) * (I * z - 1)⁻¹

/-- A root over the stretched half plane that is zero at the branch point. -/
def innerRoot (τ : ℝ → ℝ) (w : ℂ) : ℂ :=
  I * ((I * w) ^ (2⁻¹ : ℂ) - ((I * w) ^ (2⁻¹ : ℂ))⁻¹) * turnRatio τ (fold w) ^ (2⁻¹ : ℂ)

/-- The lift of the stretched half plane. -/
def halfLift (τ : ℝ → ℝ) (w : ℂ) : ℂ := I * (outerRoot τ (fold w) + innerRoot τ w) ^ 2 / 4

variable {τ : ℝ → ℝ}

/-- The square of the first root. -/
theorem outerRoot_sq (z : ℂ) : outerRoot τ z ^ 2 = 2 * (turned τ z + 1) :=
  cpow_nat_inv_pow _ two_ne_zero

/-- The first root lies in the right half plane. -/
theorem outerRoot_re_pos {z : ℂ} (h : 0 < τ z.im) : 0 < (outerRoot τ z).re := by
  have h1 : 0 < (2 * (turned τ z + 1)).re := by simp [turned]; linarith
  rw [outerRoot, cpow_inv_two_re]
  have := norm_nonneg (2 * (turned τ z + 1))
  positivity

/-- The ratio lies in the right half plane. -/
theorem turnRatio_re_pos {z : ℂ} (h : z.im ≠ -1 → 0 < (τ z.im - 1) * (z.im + 1)) :
    0 < (turnRatio τ z).re := by
  set d := I * z - 1 with hd
  have h1 : d.re = -z.im - 1 := by simp [hd]
  have h2 : d.im = z.re := by simp [hd]
  rcases eq_or_ne d 0 with h0 | h0
  · rw [turnRatio, ← hd, h0, inv_zero, mul_zero, add_zero, one_re]
    exact one_pos
  have h3 := normSq_pos.2 h0
  rw [turnRatio, ← hd, add_re, one_re, re_ofReal_mul, inv_re]
  have h4 : 0 < normSq d + (z.im + 2 - τ z.im) * d.re := by
    rw [normSq_apply, h1, h2] at h3 ⊢
    rcases eq_or_ne z.im (-1) with h5 | h5
    · rw [h5] at h3 ⊢
      nlinarith
    · nlinarith [h h5, mul_self_nonneg z.re]
  have h5 : 1 + (z.im + 2 - τ z.im) * (d.re / normSq d) =
      (normSq d + (z.im + 2 - τ z.im) * d.re) / normSq d := by field_simp
  rw [h5]
  exact div_pos h4 h3

/-- The square of the difference of a root and its inverse. -/
theorem root_sub_inv_sq {w : ℂ} (hw : w ≠ 0) :
    ((I * w) ^ (2⁻¹ : ℂ) - ((I * w) ^ (2⁻¹ : ℂ))⁻¹) ^ 2 = 2 * (I * fold w - 1) := by
  have h1 : ((I * w) ^ (2⁻¹ : ℂ)) ^ 2 = I * w := cpow_nat_inv_pow _ two_ne_zero
  have h0 : (I * w) ^ (2⁻¹ : ℂ) ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at h1
    exact mul_ne_zero I_ne_zero hw h1.symm
  have h2 : (((I * w) ^ (2⁻¹ : ℂ))⁻¹) ^ 2 = -I * w⁻¹ := by
    rw [inv_pow, h1, mul_inv, inv_I]
  rw [sub_sq, h1, h2, mul_assoc 2, mul_inv_cancel₀ h0, fold]
  ring

/-- The square of the second root. -/
theorem innerRoot_sq (h1 : τ (-1) = 1) {w : ℂ} (hw : w ≠ 0) :
    innerRoot τ w ^ 2 = 2 * (turned τ (fold w) - 1) := by
  have h2 : (turnRatio τ (fold w) ^ (2⁻¹ : ℂ)) ^ 2 = turnRatio τ (fold w) :=
    cpow_nat_inv_pow _ two_ne_zero
  rw [innerRoot, mul_pow, mul_pow, root_sub_inv_sq hw, h2, I_sq]
  set z := fold w
  rcases eq_or_ne (I * z - 1) 0 with h | h
  · have h3 : z = -I := by linear_combination (-I) * h + z * I_sq
    rw [h, h3, turned]
    simp [h1]
  · have h3 : (I * z - 1) * turnRatio τ z = I * z - 1 + (z.im + 2 - τ z.im : ℝ) := by
      rw [turnRatio]
      field_simp
    have h4 : I * z = -z.im + z.re * I := by
      apply Complex.ext <;> simp
    rw [turned]
    push_cast at h3
    linear_combination -2 * h3 - 2 * h4

/-- The covering keeps the half planes. -/
theorem im_fold_neg {w : ℂ} (hw : w.im < 0) : (fold w).im < 0 := by
  rw [im_fold]
  have := inv_nonneg.2 (normSq_nonneg w)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hw (by positivity)) two_pos

/-- The side of the second root. -/
theorem re_innerRoot (h1 : τ (-1) = 1)
    (h : ∀ a < 0, a ≠ -1 → 0 < (τ a - 1) * (a + 1)) {w : ℂ} (hw : w.im < 0) :
    (0 < w.re → (innerRoot τ w).re < 0) ∧ (w.re < 0 → 0 < (innerRoot τ w).re) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  set v := (I * w) ^ (2⁻¹ : ℂ) with hv
  set r := turnRatio τ (fold w) ^ (2⁻¹ : ℂ) with hr
  have hv2 : v ^ 2 = I * w := cpow_nat_inv_pow _ two_ne_zero
  have hvr : 0 < v.re := by
    rw [hv, cpow_inv_two_re]
    have h2 : 0 < (I * w).re := by simpa using hw
    have := norm_nonneg (I * w)
    positivity
  have hr0 : 0 < r.re := by
    have h2 := turnRatio_re_pos fun h2 => h _ (im_fold_neg hw) h2
    rw [hr, cpow_inv_two_re]
    have := norm_nonneg (turnRatio τ (fold w))
    positivity
  have hvi : 2 * (v.re * v.im) = w.re := by
    have h2 := congrArg im hv2
    simp [sq] at h2
    linarith
  set p := I * (v - v⁻¹) with hp
  have hpr : p.re = -(v.im * (1 + (normSq v)⁻¹)) := by
    rw [hp]
    simp [inv_im]
    ring
  have hpq : innerRoot τ w = p * r := rfl
  have h2 : 2 * (p.re * p.im) = -2 * (fold w).re := by
    have h3 := congrArg im (root_sub_inv_sq hw0)
    have h4 : p ^ 2 = -(v - v⁻¹) ^ 2 := by rw [hp, mul_pow, I_sq]; ring
    have h5 := congrArg im h4
    rw [neg_im, h3] at h5
    simp [sq] at h5
    linarith
  have h3 : 2 * ((p * r).re * (p * r).im) = -2 * (fold w).re := by
    have h3 := congrArg im (innerRoot_sq h1 hw0)
    rw [hpq] at h3
    simp [sq, turned] at h3
    simp
    linarith
  have h4 : p.re * (p * r).re + p.im * (p * r).im = normSq p * r.re := by
    simp [normSq_apply]
    ring
  have h5 : 0 < 1 + (normSq v)⁻¹ := by
    have := inv_nonneg.2 (normSq_nonneg v)
    positivity
  rw [hpq]
  constructor <;> intro h6
  · have h7 : p.re < 0 := by
      rw [hpr, neg_neg_iff_pos]
      refine mul_pos ?_ h5
      nlinarith
    refine re_neg_of_re_neg h7 (by linarith) ?_
    rw [h4]
    exact mul_pos (normSq_pos.2 fun h8 => by simp [h8] at h7) hr0
  · have h7 : 0 < p.re := by
      rw [hpr, neg_pos]
      refine mul_neg_of_neg_of_pos ?_ h5
      nlinarith
    have h8 := re_neg_of_re_neg (p := -p) (q := -(p * r)) (by simpa using h7)
      (by simp only [neg_re, neg_im]; linarith) (by
        simp only [neg_re, neg_im, neg_mul_neg]
        rw [h4]
        exact mul_pos (normSq_pos.2 fun h8 => by simp [h8] at h7) hr0)
    simpa using h8

/-- The lift covers the stretched half plane. -/
theorem fold_halfLift (h1 : τ (-1) = 1) {w : ℂ} (hw : w ≠ 0) :
    fold (halfLift τ w) = ⟨(fold w).re, τ (fold w).im⟩ := by
  rw [halfLift, (fold_of_roots (outerRoot_sq _) (innerRoot_sq h1 hw)).2.2, turned]
  apply Complex.ext <;> simp

/-- The values of the lift are not zero. -/
theorem halfLift_ne_zero (h1 : τ (-1) = 1) {w : ℂ} (hw : w ≠ 0) : halfLift τ w ≠ 0 :=
  (fold_of_roots (outerRoot_sq _) (innerRoot_sq h1 hw)).2.1

/-- The lift commutes with the exchange of the sheets. -/
theorem halfLift_neg_inv (h1 : τ (-1) = 1) {w : ℂ} (hw : w.im < 0) :
    halfLift τ (-w⁻¹) = -(halfLift τ w)⁻¹ := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have h2 : fold (-w⁻¹) = fold w :=
    (fold_eq_fold_iff (neg_ne_zero.2 (inv_ne_zero hw0)) hw0).2 (.inr rfl)
  have h3 : (I * -w⁻¹) ^ (2⁻¹ : ℂ) = ((I * w) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [← inv_cpow, mul_inv, inv_I, neg_mul, mul_neg]
    intro h4
    rw [arg_eq_pi_iff] at h4
    have h5 : (I * w).re = -w.im := by simp
    linarith [h4.1]
  rw [halfLift, halfLift, (fold_of_roots (outerRoot_sq _) (innerRoot_sq h1 hw0)).1, neg_neg, h2,
    innerRoot, innerRoot, h2, h3, inv_inv]
  ring

/-- The ratio is smooth. -/
theorem contDiffAt_turnRatio (hτ : ∀ a < 0, ContDiffAt ℝ ∞ τ a)
    (h1 : ∀ᶠ a in 𝓝 (-1), τ a = a + 2) {z : ℂ} (hz : z.im < 0) :
    ContDiffAt ℝ ∞ (turnRatio τ) z := by
  rcases eq_or_ne z.im (-1) with h | h
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y : ℂ in 𝓝 z, τ y.im = y.im + 2 :=
      continuous_im.continuousAt.eventually (h ▸ h1)
    filter_upwards [h2] with y hy
    rw [turnRatio, hy, sub_self, ofReal_zero, zero_mul, add_zero]
  · have h2 : I * z - 1 ≠ 0 := fun h3 => h (by
      have h4 := congrArg re h3
      simp at h4
      linarith)
    have h3 : ContDiffAt ℝ ∞ (fun y : ℂ => y.im) z := imCLM.contDiff.contDiffAt
    have h4 : ContDiffAt ℝ ∞ (fun y : ℂ => ((y.im + 2 - τ y.im : ℝ) : ℂ)) z :=
      ofRealCLM.contDiff.contDiffAt.comp z
        ((h3.add contDiffAt_const).sub ((hτ _ hz).comp z h3))
    exact contDiffAt_const.add (h4.mul (((contDiffAt_const.mul contDiffAt_id).sub
      contDiffAt_const).inv h2))

/-- The root is smooth. -/
theorem contDiffAt_root {f : ℂ → ℂ} {w : ℂ} (hf : ContDiffAt ℝ ∞ f w) (h : 0 < (f w).re) :
    ContDiffAt ℝ ∞ (fun y => f y ^ (2⁻¹ : ℂ)) w := by
  have h1 : AnalyticAt ℂ (fun u : ℂ => u ^ (2⁻¹ : ℂ)) (f w) :=
    analyticAt_id.cpow analyticAt_const (.inl h)
  exact ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ).comp w hf

/-- **The lift is smooth.** -/
theorem contDiffAt_halfLift (hτ : ∀ a < 0, ContDiffAt ℝ ∞ τ a) (hpos : ∀ a < 0, 0 < τ a)
    (h1 : ∀ᶠ a in 𝓝 (-1), τ a = a + 2) (h : ∀ a < 0, a ≠ -1 → 0 < (τ a - 1) * (a + 1))
    {w : ℂ} (hw : w.im < 0) : ContDiffAt ℝ ∞ (halfLift τ) w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hf : ContDiffAt ℝ ∞ fold w := (analyticAt_fold hw0).contDiffAt.restrict_scalars ℝ
  have hz := im_fold_neg hw
  have h2 : ContDiffAt ℝ ∞ (turned τ) (fold w) := by
    have h3 : ContDiffAt ℝ ∞ (fun y : ℂ => y.im) (fold w) := imCLM.contDiff.contDiffAt
    exact (ofRealCLM.contDiff.contDiffAt.comp (fold w) ((hτ _ hz).comp (fold w) h3)).sub
      ((ofRealCLM.contDiff.comp reCLM.contDiff).contDiffAt.mul contDiffAt_const)
  have h3 : ContDiffAt ℝ ∞ (fun y => outerRoot τ (fold y)) w := by
    refine contDiffAt_root (contDiffAt_const.mul ((h2.comp w hf).add contDiffAt_const)) ?_
    have := hpos _ hz
    simp [turned]
    linarith
  have h4 : ContDiffAt ℝ ∞ (fun y : ℂ => (I * y) ^ (2⁻¹ : ℂ)) w :=
    contDiffAt_root (contDiffAt_const.mul contDiffAt_id) (by simpa using hw)
  have h5 : (I * w) ^ (2⁻¹ : ℂ) ≠ 0 := fun h6 => mul_ne_zero I_ne_zero hw0
    ((cpow_eq_zero_iff _ _).1 h6).1
  have h6 : ContDiffAt ℝ ∞ (innerRoot τ) w :=
    (contDiffAt_const.mul (h4.sub (h4.inv h5))).mul (contDiffAt_root
      ((contDiffAt_turnRatio hτ h1 hz).comp w hf) (turnRatio_re_pos fun h7 => h _ hz h7))
  exact (contDiffAt_const.mul ((h3.add h6).pow 2)).div_const 4

/-- The covering is unbranched off the two branch points. -/
theorem isLocalDiffeomorphAt_fold {u : ℂ} (hu : u ≠ 0) (h : u ^ 2 ≠ -1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fold u := by
  refine Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_fold hu) ?_
  have h1 : HasDerivAt fold ((1 - -(u ^ 2)⁻¹) / 2) u :=
    ((hasDerivAt_id u).sub (hasDerivAt_inv hu)).div_const 2
  rw [h1.deriv, sub_neg_eq_add]
  refine div_ne_zero (fun h2 => h ?_) two_ne_zero
  rw [← inv_inj, inv_neg, inv_one]
  linear_combination h2

/-- The stretching of the half plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_stretch (hτ : ∀ a < 0, ContDiffAt ℝ ∞ τ a)
    (hd : ∀ a < 0, 0 < deriv τ a) {z : ℂ} (hz : z.im < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ => (⟨y.re, τ y.im⟩ : ℂ)) z := by
  have h1 : ∀ y : ℂ, y.im < 0 → ContDiffAt ℝ ∞ (fun y : ℂ => (⟨y.re, τ y.im⟩ : ℂ)) y :=
    fun y hy => equivRealProdCLM.symm.contDiff.contDiffAt.comp y
      (reCLM.contDiff.contDiffAt.prodMk ((hτ _ hy).comp y imCLM.contDiff.contDiffAt))
  have h2 : HasFDerivAt (fun y : ℂ => (⟨y.re, τ y.im⟩ : ℂ))
      ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (reCLM.prod (deriv τ z.im • imCLM))) z :=
    equivRealProdCLM.symm.hasFDerivAt.comp z (reCLM.hasFDerivAt.prodMk
      (((hτ _ hz).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt))
  have h3 := (hd _ hz).ne'
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    ((isOpen_lt continuous_im continuous_const).eventually_mem hz |>.mono h1) h2 ⟨?_, fun b => ?_⟩
  · intro a b hab
    have h4 : (⟨a.re, deriv τ z.im * a.im⟩ : ℂ) = ⟨b.re, deriv τ z.im * b.im⟩ := hab
    have h5 := congrArg re h4
    have h6 := congrArg im h4
    exact Complex.ext h5 (mul_left_cancel₀ h3 h6)
  · refine ⟨⟨b.re, b.im / deriv τ z.im⟩, ?_⟩
    show (⟨b.re, deriv τ z.im * (b.im / deriv τ z.im)⟩ : ℂ) = b
    rw [mul_div_cancel₀ _ h3]

/-- The branch point is fixed. -/
theorem fold_neg_I : fold (-I) = -I := by
  rw [fold, inv_neg, inv_I]
  ring

/-- The lift is unbranched at the branch point. -/
theorem isLocalDiffeomorphAt_halfLift_neg_I (h1 : ∀ᶠ a in 𝓝 (-1), τ a = a + 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (halfLift τ) (-I) := by
  have h0 : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hI : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  have hf0 := fold_neg_I
  set A : ℂ → ℂ := fun w => (2 * (3 - I * fold w)) ^ (2⁻¹ : ℂ)
  set v : ℂ → ℂ := fun w => (I * w) ^ (2⁻¹ : ℂ)
  set L : ℂ → ℂ := fun w => I * (A w + I * (v w - (v w)⁻¹)) ^ 2 / 4
  have hL : L =ᶠ[𝓝 (-I)] halfLift τ := by
    have h2 : Tendsto (fun w => (fold w).im) (𝓝 (-I)) (𝓝 (-1)) := by
      have h3 := continuous_im.continuousAt.comp (analyticAt_fold h0).continuousAt
      simpa [ContinuousAt, hf0, Function.comp_def] using h3
    filter_upwards [h2.eventually h1] with w hw
    have h3 : turned τ (fold w) + 1 = 3 - I * fold w := by
      rw [turned, hw]
      apply Complex.ext <;> simp
      ring
    have h4 : turnRatio τ (fold w) = 1 := by
      rw [turnRatio, hw, sub_self, ofReal_zero, zero_mul, add_zero]
    show _ = I * (outerRoot τ (fold w) + innerRoot τ w) ^ 2 / 4
    rw [outerRoot, innerRoot, h3, h4, one_cpow, mul_one]
  have hA0 : 2 * (3 - I * fold (-I)) = 4 := by rw [hf0, hI]; norm_num
  have hf : HasDerivAt fold 0 (-I) := by
    refine (((hasDerivAt_id _).sub (hasDerivAt_inv h0)).div_const 2).congr_deriv ?_
    simp
  have hA : HasDerivAt A 0 (-I) := by
    have h2 := (((hf.const_mul I).const_sub 3).const_mul 2).cpow_const (c := 2⁻¹)
      (by rw [hA0]; simp)
    simpa using h2
  have hv1 : v (-I) = 1 := by simp only [v, hI, one_cpow]
  have hv : HasDerivAt v (I / 2) (-I) := by
    refine (((hasDerivAt_id (-I)).const_mul I).cpow_const (c := 2⁻¹)
      (by simp [hI])).congr_deriv ?_
    rw [id_eq, hI, one_cpow]
    ring
  have hB : HasDerivAt (fun w => I * (v w - (v w)⁻¹)) (-1) (-I) := by
    refine ((hv.sub (hv.fun_inv (by rw [hv1]; exact one_ne_zero))).const_mul I).congr_deriv ?_
    rw [hv1]
    linear_combination I_sq
  have h2 : HasDerivAt L (-(I * A (-I) / 2)) (-I) := by
    refine ((((hA.fun_add hB).fun_pow 2).const_mul I).div_const 4).congr_deriv ?_
    rw [hv1]
    norm_num
    ring
  have h3 : AnalyticAt ℂ L (-I) := by
    have h4 : AnalyticAt ℂ (fun w => 2 * (3 - I * fold w)) (-I) :=
      analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (analyticAt_fold h0)))
    have h5 : AnalyticAt ℂ A (-I) := h4.cpow analyticAt_const (by rw [hA0]; simp)
    have h6 : AnalyticAt ℂ (fun w => I * w) (-I) := analyticAt_const.mul analyticAt_id
    have h7 : AnalyticAt ℂ v (-I) := h6.cpow analyticAt_const (by rw [hI]; simp)
    exact (analyticAt_const.mul ((h5.add (analyticAt_const.mul (h7.sub (h7.inv
      (by rw [hv1]; exact one_ne_zero))))).pow 2)).div_const
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (Manifold.isLocalDiffeomorphAt_of_analyticAt h3 ?_) hL
  rw [h2.deriv]
  refine neg_ne_zero.2 (div_ne_zero (mul_ne_zero I_ne_zero fun h4 => ?_) two_ne_zero)
  have h5 : A (-I) ^ 2 = 2 * (3 - I * fold (-I)) := cpow_nat_inv_pow _ two_ne_zero
  rw [h4, hA0] at h5
  norm_num at h5

/-- Points over a half plane. -/
theorem im_pos_of_im_fold_pos {u : ℂ} (h : 0 < (fold u).im) : 0 < u.im := by
  rw [im_fold, div_pos_iff_of_pos_right two_pos] at h
  have := inv_nonneg.2 (normSq_nonneg u)
  exact (pos_iff_pos_of_mul_pos h).2 (by positivity)

/-- Points over the other half plane. -/
theorem im_neg_of_im_fold_neg {u : ℂ} (h : (fold u).im < 0) : u.im < 0 := by
  by_contra h1
  rw [im_fold] at h
  have := inv_nonneg.2 (normSq_nonneg u)
  exact h.not_ge (div_nonneg (mul_nonneg (not_lt.1 h1) (by positivity)) two_pos.le)

/-- **A stretching of the half plane lifts to the double covering.**  The lift exchanges the sheets
in the quarter with positive real part. -/
theorem exists_halfLift (hτ : ∀ a < 0, ContDiffAt ℝ ∞ τ a ∧ 0 < deriv τ a)
    (him : τ '' Iio 0 = Ioi 0) (hev : ∀ᶠ a in 𝓝 (-1), τ a = a + 2) :
    ∃ L : ℂ → ℂ, StrictMonoOn τ (Iio 0) ∧ BijOn L {w | w.im < 0} {w | 0 < w.im} ∧
      ∀ w : ℂ, w.im < 0 → fold (L w) = ⟨(fold w).re, τ (fold w).im⟩ ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧ (0 < w.re → ‖L w‖ < 1) ∧
          (w.re < 0 → 1 < ‖L w‖) := by
  have h1 : τ (-1) = 1 := by rw [hev.self_of_nhds]; norm_num
  have hmono : StrictMonoOn τ (Iio 0) := strictMonoOn_of_deriv_pos (convex_Iio 0)
    (fun a ha => (hτ a ha).1.continuousAt.continuousWithinAt) fun a ha => (hτ a (by
      simpa using ha)).2
  have hpos (a : ℝ) (ha : a < 0) : 0 < τ a := him.subset ⟨a, ha, rfl⟩
  have hsign (a : ℝ) (ha : a < 0) (h : a ≠ -1) : 0 < (τ a - 1) * (a + 1) := by
    rcases lt_or_gt_of_ne h with h | h
    · have h2 := hmono ha (show (-1 : ℝ) < 0 by norm_num) h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h2 := hmono (show (-1 : ℝ) < 0 by norm_num) ha h
      exact mul_pos (by linarith) (by linarith)
  have hne {w : ℂ} (hw : w.im < 0) : w ≠ 0 := fun h => by simp [h] at hw
  have hmaps : MapsTo (halfLift τ) {w | w.im < 0} {w | 0 < w.im} := fun w hw =>
    im_pos_of_im_fold_pos (by
      rw [fold_halfLift h1 (hne hw)]
      exact hpos _ (im_fold_neg hw))
  -- the branch point
  have hI {w : ℂ} (hw : w.im < 0) (h : halfLift τ w ^ 2 = -1) : w = -I := by
    have h2 : halfLift τ w = I := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans I_sq.symm) with h3 | h3
      · exact h3
      · have h4 : 0 < (halfLift τ w).im := hmaps hw
        rw [h3] at h4
        simp at h4
        linarith
    have h3 := fold_halfLift h1 (hne hw)
    rw [h2, fold, inv_I] at h3
    have h4 := congrArg re h3
    have h5 := congrArg im h3
    simp at h4 h5
    have h6 : (fold w).im = -1 := hmono.injOn (im_fold_neg hw) (show (-1 : ℝ) < 0 by norm_num)
      (by rw [← h5, h1])
    have h7 : fold w = fold (-I) := by
      rw [fold_neg_I]
      apply Complex.ext
      · simp [← h4]
      · simp [h6]
    rcases (fold_eq_fold_iff (hne hw) (neg_ne_zero.2 I_ne_zero)).1 h7 with h8 | h8
    · exact h8
    · rw [h8, inv_neg, inv_I, neg_neg]
  refine ⟨halfLift τ, hmono, ⟨hmaps, ?_, ?_⟩, fun w hw => ⟨fold_halfLift h1 (hne hw),
    ?_, fun h => (norm_of_roots (outerRoot_sq _) (innerRoot_sq h1 (hne hw)) (outerRoot_re_pos
      (hpos _ (im_fold_neg hw)))).1 ((re_innerRoot h1 hsign hw).1 h), fun h => (norm_of_roots
        (outerRoot_sq _) (innerRoot_sq h1 (hne hw)) (outerRoot_re_pos
          (hpos _ (im_fold_neg hw)))).2 ((re_innerRoot h1 hsign hw).2 h)⟩⟩
  · intro w hw w' hw' h
    have h2 : fold w = fold w' := by
      have h3 := congrArg fold h
      rw [fold_halfLift h1 (hne hw), fold_halfLift h1 (hne hw')] at h3
      have h4 := congrArg re h3
      have h5 := congrArg im h3
      exact Complex.ext h4 (hmono.injOn (im_fold_neg hw) (im_fold_neg hw') h5)
    rcases (fold_eq_fold_iff (hne hw) (hne hw')).1 h2 with h3 | h3
    · exact h3
    · rw [h3, halfLift_neg_inv h1 hw'] at h
      have h4 : halfLift τ w' ^ 2 = -1 := by
        have h5 := mul_inv_cancel₀ (halfLift_ne_zero h1 (hne hw'))
        linear_combination -h5 - halfLift τ w' * h
      rw [h3, hI hw' h4, inv_neg, inv_I, neg_neg]
  · intro u hu
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu
    have hu1 : 0 < (fold u).im := by
      rw [im_fold]
      have := inv_nonneg.2 (normSq_nonneg u)
      exact div_pos (mul_pos hu (by positivity)) two_pos
    obtain ⟨a, ha, h2⟩ := him.superset hu1
    obtain ⟨w, -, h3⟩ := exists_fold_eq ⟨(fold u).re, a⟩
    have hw : w.im < 0 := im_neg_of_im_fold_neg (by rw [h3]; exact ha)
    have h4 : fold (halfLift τ w) = fold u := by
      rw [fold_halfLift h1 (hne hw), h3, h2]
    rcases (fold_eq_fold_iff (halfLift_ne_zero h1 (hne hw)) hu0).1 h4 with h5 | h5
    · exact ⟨w, hw, h5⟩
    · refine ⟨-w⁻¹, ?_, ?_⟩
      · show (-w⁻¹).im < 0
        rw [neg_im, inv_im, neg_div, neg_neg]
        exact div_neg_of_neg_of_pos hw (normSq_pos.2 (hne hw))
      · rw [halfLift_neg_inv h1 hw, h5, inv_neg, inv_inv, neg_neg]
  · by_cases h2 : w = -I
    · rw [h2]
      exact isLocalDiffeomorphAt_halfLift_neg_I hev
    · refine .of_comp_left (contDiffAt_halfLift (fun a ha => (hτ a ha).1) hpos hev hsign
        hw).continuousAt (isLocalDiffeomorphAt_fold (halfLift_ne_zero h1 (hne hw))
          fun h => h2 (hI hw h)) ?_
      have h3 : w ^ 2 ≠ -1 := fun h3 => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h3.trans I_sq.symm) with h4 | h4
        · rw [h4, I_im] at hw
          linarith
        · exact h2 h4
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_fold (hne hw) h3).comp _ _ (isLocalDiffeomorphAt_stretch
          (fun a ha => (hτ a ha).1) (fun a ha => (hτ a ha).2) (im_fold_neg hw))) ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hw] with y hy
      exact (fold_halfLift h1 (hne hy)).symm

end FurtherProofs.InstantonKnot.Join
