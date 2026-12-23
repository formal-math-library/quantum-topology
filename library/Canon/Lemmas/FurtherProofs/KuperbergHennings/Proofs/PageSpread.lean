/-
The library page of an open book as a disc with a cluster of holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun

/-!
# The page as a disc with a cluster of holes

The page of the open book of a braid is a disc with a hole of radius `1 / 20` about each slot.  The
map `spread n` carries it onto the domain of `discFun n`, the unit disc with a cluster of small
holes.  On most of the page it is the similarity `shrink n`, near the outer circle it stretches the
page to the unit circle.

## Main definitions

* `FurtherProofs.KuperbergHennings.spread n`: the map.

## Main results

* `bijective_spread`, `contDiff_spread`: it is smooth and bijective.
* `discFun_spread_nonpos_iff`, `discFun_spread_neg_iff`: it carries the page and its interior onto
  the domain and its interior.
-/

open scoped ContDiff Topology
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-! ### Maps along rays -/

/-- A map which stretches the rays from the origin by a continuous positive factor, bounded from
below and increasing along the rays, is bijective. -/
theorem bijective_stretch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {δ : ℝ}
    (hg : Continuous g) (hδ : 0 < δ) (hle : ∀ x, δ ≤ g x)
    (hmono : ∀ x, ∀ c : ℝ, 1 ≤ c → g x ≤ g (c • x)) : Function.Bijective fun x => g x • x := by
  have hpos : ∀ x, 0 < g x := fun x => hδ.trans_le (hle x)
  have key : ∀ x y, g x • x = g y • y → g y ≤ g x → x = y := fun x y hxy h => by
    have hy : y = (g x / g y) • x := by
      rw [div_eq_inv_mul, mul_smul, hxy, smul_smul, inv_mul_cancel₀ (hpos y).ne', one_smul]
    have h₁ := hmono x _ ((one_le_div (hpos y)).2 h)
    rw [← hy] at h₁
    rw [hy, h.antisymm h₁, div_self (hpos x).ne', one_smul]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact (le_total (g y) (g x)).elim (key x y hxy) fun h => (key y x hxy.symm h).symm
  · have hc : Continuous fun c : ℝ => g (c • z) * c :=
      (hg.comp (continuous_id.smul continuous_const)).mul continuous_id
    have h₁ : 1 ≤ g (δ⁻¹ • z) * δ⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hδ).2 (hle _)
    obtain ⟨c, -, h⟩ := intermediate_value_Icc (inv_pos.2 hδ).le hc.continuousOn
      ⟨by simp, h₁⟩
    exact ⟨c • z, by simpa only [smul_smul, one_smul] using congrArg (· • z) h⟩

/-! ### The page as a disc -/

/-- The cut-off of the stretching: `0` up to the distance `n + 35 / 4` from `-9` and `1` from the
outer circle on. -/
def spreadCut (n : ℕ) (q : ℂ) : ℝ :=
  smoothTransition (16 / (8 * n + 71) * (‖q + 9‖ ^ 2 - (n + 35 / 4) ^ 2))

/-- **The page as a disc with a cluster of holes.** -/
def spread (n : ℕ) (q : ℂ) : ℂ :=
  shrink n q + spreadCut n q • ((q + 9) / (n + 9) - shrink n q)

theorem continuous_spreadCut (n : ℕ) : Continuous (spreadCut n) :=
  smoothTransition.continuous.comp (by fun_prop)

theorem spreadCut_mono {p q : ℂ} (h : ‖p + 9‖ ≤ ‖q + 9‖) : spreadCut n p ≤ spreadCut n q :=
  smoothTransition.monotone (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _) (by positivity))

theorem spreadCut_of_le {q : ℂ} (h : ‖q + 9‖ ≤ n + 35 / 4) : spreadCut n q = 0 :=
  smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)))

theorem spreadCut_of_ge {q : ℂ} (h : n + 9 ≤ ‖q + 9‖) : spreadCut n q = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h₁ : (n + 9 : ℝ) ^ 2 ≤ ‖q + 9‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  nlinarith

/-- On most of the page the map is a similarity. -/
theorem spread_of_le {q : ℂ} (h : ‖q + 9‖ ≤ n + 35 / 4) : spread n q = shrink n q := by
  rw [spread, spreadCut_of_le h, zero_smul, add_zero]

/-- From the outer circle on the map is a similarity about the centre of the page. -/
theorem spread_of_ge {q : ℂ} (h : n + 9 ≤ ‖q + 9‖) : spread n q = (q + 9) / (n + 9) := by
  rw [spread, spreadCut_of_ge h, one_smul, add_sub_cancel]

/-- The map is smooth. -/
theorem contDiff_spread (n : ℕ) : ContDiff ℝ ∞ (spread n) :=
  (contDiff_shrink n).add ((smoothTransition.contDiff.comp (contDiff_const.mul
    (((contDiff_id.add contDiff_const).norm_sq ℝ).sub contDiff_const))).smul
      (((contDiff_id.add contDiff_const).div_const _).sub (contDiff_shrink n)))

/-- The closed box about the slots lies where the map is a similarity. -/
theorem norm_add_nine_le_of_box {q : ℂ} (h₁ : -1 ≤ q.re) (h₂ : q.re ≤ n - 1 / 2)
    (h₃ : |q.im| ≤ 1) : ‖q + 9‖ ≤ n + 35 / 4 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have him : q.im ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h₃
  simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
  nlinarith

/-- **The map is bijective.** -/
theorem bijective_spread (n : ℕ) : Function.Bijective (spread n) := by
  -- the two similarities agree at `P`, and the map stretches the rays from this point
  set c : ℝ := (31 * n + 15) * (n + 9) / (2 * (19 * n + 11)) with hc
  set P : ℂ := c - 9 with hP
  set δ : ℝ := (20 * (n + 1))⁻¹ with hδ
  set μ : ℝ := (n + 9)⁻¹ with hμ
  have hn : (0 : ℝ) ≤ n := by positivity
  have hδμ : δ ≤ μ := inv_anti₀ (by positivity) (by linarith)
  have hPc : ‖P + 9‖ ≤ n + 35 / 4 := by
    rw [hP, sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hc,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hP' : (P + 9) / (n + 9) = shrink n P := by
    have h : c / (n + 9) = 4 / 5 + (c - 9 - (n - 1) / 2) / (20 * (n + 1)) := by
      rw [hc]
      field_simp
      ring
    rw [hP, sub_add_cancel, shrink]
    simpa using congrArg Complex.ofReal h
  have e : ∀ x, spread n (P + x) = (δ + (μ - δ) * spreadCut n (P + x)) • x + shrink n P := by
    intro x
    have h₁ : shrink n (P + x) = shrink n P + δ * x := by
      simp only [shrink, hδ]
      push_cast
      ring
    have h₂ : (P + x + 9) / (n + 9) = shrink n P + μ * x := by
      rw [← hP', hμ]
      push_cast
      ring
    rw [spread, h₁, h₂]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hb : Function.Bijective fun x => (δ + (μ - δ) * spreadCut n (P + x)) • x := by
    refine bijective_stretch (δ := δ) ?_ (by positivity) (fun x => ?_) fun x t ht => ?_
    · exact continuous_const.add (continuous_const.mul ((continuous_spreadCut n).comp
        (continuous_const.add continuous_id)))
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hδμ) (smoothTransition.nonneg _))
    · refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hδμ)) _
      rcases le_or_gt ‖P + x + 9‖ (n + 35 / 4) with h | h
      · rw [spreadCut_of_le h]
        exact smoothTransition.nonneg _
      · refine spreadCut_mono ?_
        have h₁ : t • (P + x + 9) = P + t • x + 9 + (t - 1) • (P + 9) := by
          simp only [Complex.real_smul]
          push_cast
          ring
        have h₂ := norm_add_le (P + t • x + 9) ((t - 1) • (P + 9))
        rw [← h₁, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h₂
        nlinarith
  have h := ((Equiv.addRight (shrink n P)).bijective.comp hb).comp (Equiv.subRight P).bijective
  convert h using 1
  funext q
  have := e (q - P)
  rw [add_sub_cancel] at this
  simpa using this

/-- Inside the outer circle the map goes into the open disc. -/
theorem norm_spread_lt {q : ℂ} (h : ‖q + 9‖ < n + 9) : ‖spread n q‖ < 1 := by
  have hn : (0 : ℝ) ≤ n := by positivity
  have h₁ : ‖(q + 9) / (n + 9)‖ < 1 := by
    rw [norm_div, div_lt_one, show (n + 9 : ℂ) = ((n + 9 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact h
    · exact norm_pos_iff.2 (by norm_cast)
  have h₂ : ‖shrink n q‖ < 1 := by
    have h' : (n + 1 : ℂ) ≠ 0 := by norm_cast
    have e : shrink n q =
        ((31 * n + 15) / (40 * (n + 1)) : ℝ) + (q + 9) / (20 * (n + 1) : ℝ) := by
      rw [shrink]
      push_cast
      field_simp
      ring
    have h₀ := norm_add_le (((31 * n + 15) / (40 * (n + 1)) : ℝ) : ℂ) ((q + 9) / (20 * (n + 1) : ℝ))
    rw [← e, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h₀
    refine h₀.trans_lt ?_
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
    nlinarith
  have h₃ : 0 ≤ spreadCut n q := smoothTransition.nonneg _
  have h₄ : spreadCut n q ≤ 1 := smoothTransition.le_one _
  exact mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 |>.add_smul_sub_mem (mem_ball_zero_iff.2 h₂)
    (mem_ball_zero_iff.2 h₁) ⟨h₃, h₄⟩)

/-- On the outer circle and outside the map is a similarity about the centre. -/
theorem norm_spread_of_ge {q : ℂ} (h : n + 9 ≤ ‖q + 9‖) : ‖spread n q‖ = ‖q + 9‖ / (n + 9) := by
  rw [spread_of_ge h, norm_div, show (n + 9 : ℂ) = ((n + 9 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The distances from the slots, before and after the map. -/
theorem norm_expand_spread_sub (q : ℂ) (k : Fin n) :
    ‖expand n (spread n q) - k.val‖ = ‖q - k.val‖ ∨
      1 / 20 < ‖expand n (spread n q) - k.val‖ ∧ 1 / 20 < ‖q - k.val‖ := by
  have hk : ‖(k.val : ℂ) + 9‖ ≤ n + 8 := by
    have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have near : ∀ p : ℂ, ‖p - k.val‖ ≤ 1 / 20 → ‖p + 9‖ ≤ n + 35 / 4 := fun p hp => by
    have := norm_add_le (p - k.val) (k.val + 9)
    rw [← add_assoc, sub_add_cancel] at this
    linarith
  rcases le_or_gt ‖q + 9‖ (n + 35 / 4) with h | h
  · left
    rw [spread_of_le h, expand_shrink]
  · refine .inr ⟨?_, lt_of_not_ge fun h' => (near q h').not_gt h⟩
    by_contra h'
    have h₁ := near _ (not_lt.1 h')
    have h₂ := spread_of_le h₁
    rw [shrink_expand] at h₂
    rw [(bijective_spread n).injective h₂] at h₁
    exact h₁.not_gt h

/-- **The map carries the page onto the disc with holes.** -/
theorem discFun_spread_nonpos_iff {q : ℂ} : discFun n (spread n q) ≤ 0 ↔ q ∈ page n := by
  rw [discFun_nonpos_iff]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rcases lt_or_ge ‖q + 9‖ (n + 9) with h | h
    · exact iff_of_true (norm_spread_lt h).le h.le
    · rw [norm_spread_of_ge h, div_le_one (by positivity)]
  · rcases norm_expand_spread_sub q k with h | h
    · rw [h]
    · exact iff_of_true h.1.le h.2.le

/-- **The map carries the interior of the page onto the interior of the disc with holes.** -/
theorem discFun_spread_neg_iff {q : ℂ} : discFun n (spread n q) < 0 ↔ q ∈ pageInterior n := by
  rw [discFun_neg_iff]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rcases lt_or_ge ‖q + 9‖ (n + 9) with h | h
    · exact iff_of_true (norm_spread_lt h) h
    · rw [norm_spread_of_ge h, div_lt_one (by positivity)]
  · rcases norm_expand_spread_sub q k with h | h
    · rw [h]
    · exact iff_of_true h.1 h.2

end FurtherProofs.KuperbergHennings

end
