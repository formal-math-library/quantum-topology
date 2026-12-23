/-
The function of the disc with a cluster of holes as a product.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun

/-!
# The factors of the function of the disc with a cluster of holes

Up to a positive factor which does not see the holes, `discFun n` is the product of the function of
the unit disc and a function of the distances from the holes.

## Main definitions

* `FurtherProofs.KuperbergHennings.discScale`: the positive factor.

## Main results

* `discScale_pos`, `contDiff_discScale`, `neg_discFun_eq`.
* `one_sub_sum_holeBump_pos_iff`: the sign of the factor of the holes.
-/

open scoped ContDiff Topology
open Filter DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The factor of `discFun n` which depends on the cluster only. -/
def discScale (p : ℂ) : ℝ :=
  1 - clusterCut p + 9 / 25 * clusterCut p / (1 - ‖p‖ ^ 2)

/-- Away from the cluster the factor is `1`. -/
theorem discScale_of_far {p : ℂ} (h : 3 / 20 ≤ ‖p - 4 / 5‖) : discScale p = 1 := by
  rw [discScale, clusterCut_of_ge h]
  simp

/-- Near the cluster one is inside the disc. -/
theorem one_sub_norm_sq_pos {p : ℂ} (h : ‖p - 4 / 5‖ < 3 / 20) : 0 < 1 - ‖p‖ ^ 2 :=
  sub_pos.2 (pow_lt_one₀ (norm_nonneg p) (norm_lt_one_of_lt h) two_ne_zero)

/-- The factor is positive. -/
theorem discScale_pos (p : ℂ) : 0 < discScale p := by
  rcases le_or_gt (3 / 20) ‖p - 4 / 5‖ with h | h
  · rw [discScale_of_far h]
    exact one_pos
  have h₁ := one_sub_norm_sq_pos h
  have h₂ : 0 ≤ clusterCut p := Real.smoothTransition.nonneg _
  have h₃ : clusterCut p ≤ 1 := Real.smoothTransition.le_one _
  rw [discScale]
  rcases h₃.eq_or_lt with h₄ | h₄
  · rw [h₄, sub_self, zero_add]
    positivity
  · have : 0 ≤ 9 / 25 * clusterCut p / (1 - ‖p‖ ^ 2) := by positivity
    linarith

/-- The cut-off of the cluster is smooth. -/
theorem contDiff_clusterCut : ContDiff ℝ ∞ clusterCut :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

/-- The factor is smooth. -/
theorem contDiff_discScale : ContDiff ℝ ∞ discScale := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge ‖p‖ 1 with h | h
  · have h₁ : 1 - ‖p‖ ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ (norm_nonneg p) h two_ne_zero)).ne'
    exact (contDiff_const.sub contDiff_clusterCut).contDiffAt.add
      ((contDiff_const.mul contDiff_clusterCut).contDiffAt.div
        (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt h₁)
  · have h₁ : 3 / 20 < ‖p - 4 / 5‖ := by
      by_contra h'
      exact h.not_gt (by
        have := norm_le_norm_add_norm_sub' p (4 / 5)
        norm_num at this
        linarith)
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous fun x : ℂ => ‖x - 4 / 5‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually_const_lt h₁] with x hx
    exact discScale_of_far hx.le

/-- A slot whose bump does not vanish is near. -/
theorem sum_holeBump_eq_zero_or (p : ℂ) :
    ∑ k : Fin n, holeBump (400 * ‖expand n p - k.val‖ ^ 2) = 0 ∨ clusterCut p = 1 := by
  by_cases h : ∃ k : Fin n, ‖expand n p - k.val‖ < 1 / 15
  · obtain ⟨k, hk⟩ := h
    exact .inr (clusterCut_of_le ((norm_sub_le_of_near (k := k) (by linarith)).trans (by norm_num)))
  · push Not at h
    exact .inl (Finset.sum_eq_zero fun k _ => holeBump_eq_zero (h k))

/-- **The factors of the function.** -/
theorem neg_discFun_eq (n : ℕ) (p : ℂ) : -discFun n p = discScale p * (1 - ‖p‖ ^ 2) *
    (1 - ∑ k : Fin n, holeBump (400 * ‖expand n p - k.val‖ ^ 2)) := by
  rcases le_or_gt (3 / 20) ‖p - 4 / 5‖ with h | h
  · rw [discFun_of_far h, discScale_of_far h, Finset.sum_eq_zero fun k _ => holeBump_eq_zero
      (by linarith [one_le_of_far h k])]
    ring
  have h₁ : discScale p * (1 - ‖p‖ ^ 2) =
      (1 - clusterCut p) * (1 - ‖p‖ ^ 2) + 9 / 25 * clusterCut p := by
    rw [discScale, add_mul, div_mul_cancel₀ _ (one_sub_norm_sq_pos h).ne']
  rw [h₁, discFun]
  rcases sum_holeBump_eq_zero_or (n := n) p with h₂ | h₂ <;> rw [h₂] <;> ring

/-- Near a slot its bump alone counts. -/
theorem sum_holeBump_of_near {q : ℂ} {k : Fin n} (h : ‖q - k.val‖ < 1 / 15) :
    ∑ j : Fin n, holeBump (400 * ‖q - j.val‖ ^ 2) = holeBump (400 * ‖q - k.val‖ ^ 2) :=
  Finset.sum_eq_single k (fun j _ hj => holeBump_eq_zero (by
    linarith [norm_sub_slot_ge h.le (j := j.val) fun e => hj (Fin.ext e)]))
    fun hk => absurd (Finset.mem_univ k) hk

/-- The factor of the holes is positive outside the closed holes. -/
theorem one_sub_sum_holeBump_pos_iff {q : ℂ} :
    0 < 1 - ∑ k : Fin n, holeBump (400 * ‖q - k.val‖ ^ 2) ↔
      ∀ k : Fin n, 1 < 400 * ‖q - k.val‖ ^ 2 := by
  by_cases h : ∃ k : Fin n, ‖q - k.val‖ < 1 / 15
  · obtain ⟨k, hk⟩ := h
    rw [sum_holeBump_of_near hk, sub_pos, holeBump_lt_one_iff,
      forall_slot_iff hk (P := fun r => 1 < 400 * r ^ 2) fun r hr => by nlinarith]
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ => holeBump_eq_zero (h k)]
    exact iff_of_true (by norm_num) fun k => by nlinarith [h k]

end FurtherProofs.KuperbergHennings

end
