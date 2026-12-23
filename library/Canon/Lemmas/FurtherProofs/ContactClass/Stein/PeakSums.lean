/-
Sums of peak functions over a net.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Peaks

/-!
# Sums of peak functions

A sum of terms over a net of mesh `1 / R` is at each point a sum of few terms up to a remainder that
is exponentially small.

## Main results

* `FurtherProofs.ContactClass.Stein.norm_peakSum_le`: the size of a sum.
* `FurtherProofs.ContactClass.Stein.norm_peakSum_le_of_far`: the size of a sum of distant terms.
-/

open Set Finset

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {N : Finset (ℂ × ℂ)}

/-- The sum of the terms with coefficients `q a` over the points `a` of a finite set. -/
def peakSum (R : ℝ) (u : ℂ × ℂ → ℝ) (h : ℂ × ℂ → ℂ) (q : N → Fin 3 → ℂ) (b : ℂ × ℂ) : ℂ :=
  ∑ a : N, peakTerm R u h a (q a) b

variable {u : ℂ × ℂ → ℝ} {h : ℂ × ℂ → ℂ} {b : ℂ × ℂ} {q : N → Fin 3 → ℂ} {R l m t : ℝ}

/-- A sum of terms is holomorphic. -/
theorem differentiable_peakSum (hh : Differentiable ℂ h) : Differentiable ℂ (peakSum R u h q) :=
  Differentiable.fun_sum fun a _ => differentiable_peakTerm hh R (q a)

/-- The Gaussian factor is exponentially small. -/
theorem gaussian_le {s : ℝ} (hl : 0 < l) (ht : 12 / l ≤ t) (hs : t ≤ s) :
    (1 + 2 * s) * Real.exp (-(l / 4 * s ^ 2)) ≤ Real.exp (-t) := by
  have h0 : 0 < 12 / l := by positivity
  have hs0 : 0 < s := (h0.trans_le ht).trans_le hs
  have h1 : 1 + 2 * s ≤ Real.exp (2 * s) := le_sub_iff_add_le.1
      (le_sub_iff_add_le'.2 (Real.add_one_le_exp (2 * s)))
  have h2 : 3 * s ≤ l / 4 * s ^ 2 := by
    have := (div_le_iff₀ hl).1 (ht.trans hs)
    nlinarith
  calc _ ≤ Real.exp (2 * s) * Real.exp (-(l / 4 * s ^ 2)) := by gcongr
    _ = Real.exp (2 * s - l / 4 * s ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **Distant terms.**  A sum of terms whose centres have distance at least `t / R` is small. -/
theorem norm_peakSum_le_of_far (hR : 0 ≤ R) (hl : 0 < l) (ht : 12 / l ≤ t)
    (hrem : ∀ a ∈ N, l / 2 * ‖b - a‖ ^ 2 ≤ remainder u a b) (hq : ∀ a, ‖q a‖ ≤ m)
    (hfar : ∀ a : N, R * ‖b - a‖ < t → q a = 0) :
    ‖peakSum R u h q b‖ ≤
      m * (N.card * Real.exp (-t)) * Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : N, ‖peakTerm R u h a (q a) b‖
      ≤ ∑ _a : N, m * Real.exp (-t) * Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hm : 0 ≤ m := (norm_nonneg _).trans (hq a)
        rcases lt_or_ge (R * ‖b - a‖) t with h1 | h1
        · rw [hfar a h1, peakTerm]
          simp only [Pi.zero_apply, zero_mul, add_zero, mul_zero, norm_zero]
          positivity
        · refine (norm_peakTerm_le hR (q a) (hrem a a.2)).trans ?_
          gcongr
          · exact hq a
          · exact gaussian_le hl ht h1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]; ring

/-- **The size of a sum of terms.** -/
theorem norm_peakSum_le (hR : 0 < R) (hl : 0 < l) (ht : 12 / l ≤ t) (ht1 : 1 ≤ t)
    (hN : #{a ∈ N | ‖b - a‖ ≤ t / R} ≤ (8 * t) ^ 4)
    (hrem : ∀ a ∈ N, l / 2 * ‖b - a‖ ^ 2 ≤ remainder u a b) (hm : 0 ≤ m) (hq : ∀ a, ‖q a‖ ≤ m) :
    ‖peakSum R u h q b‖ ≤ m * ((8 * t) ^ 4 * (1 + 2 * t) + N.card * Real.exp (-t)) *
      Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) := by
  classical
  set W := Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) with hW
  let N₁ : Finset N := {a | ‖b - a‖ ≤ t / R}
  let q₂ : N → Fin 3 → ℂ := fun a => if ‖b - a‖ ≤ t / R then 0 else q a
  have hN₁ : (N₁.card : ℝ) ≤ (8 * t) ^ 4 := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
      Subtype.val_injective.injOn)) hN
    exact Finset.mem_filter.2 ⟨a.2, (Finset.mem_filter.1 ha).2⟩
  have h1 : peakSum R u h q b = ∑ a ∈ N₁, peakTerm R u h a (q a) b + peakSum R u h q₂ b := by
    rw [peakSum, peakSum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ‖b - a‖ ≤ t / R <;> simp [q₂, ha, peakTerm]
  have h2 : ‖peakSum R u h q₂ b‖ ≤ m * (N.card * Real.exp (-t)) * W := by
    refine norm_peakSum_le_of_far hR.le hl ht hrem (fun a => ?_) fun a hlt => ?_
    · simp only [q₂]
      split
      · simpa using hm
      · exact hq a
    · simp only [q₂]
      rw [if_pos]
      rw [le_div_iff₀ hR, mul_comm]
      exact hlt.le
  have h3 : ‖∑ a ∈ N₁, peakTerm R u h a (q a) b‖ ≤ m * ((8 * t) ^ 4 * (1 + 2 * t)) * W := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ N₁, ‖peakTerm R u h a (q a) b‖ ≤ ∑ _a ∈ N₁, m * (1 + 2 * t) * W := by
          refine Finset.sum_le_sum fun a ha => ?_
          refine (norm_peakTerm_le hR.le (q a) (hrem a a.2)).trans ?_
          have e1 : R * ‖b - a‖ ≤ t := by
            have := (Finset.mem_filter.1 ha).2
            rwa [le_div_iff₀ hR, mul_comm] at this
          have e2 : Real.exp (-(l / 4 * (R * ‖b - a‖) ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          gcongr
          · exact hq a
          · calc (1 + 2 * (R * ‖b - a‖)) * Real.exp (-(l / 4 * (R * ‖b - a‖) ^ 2))
                ≤ (1 + 2 * t) * 1 := by gcongr
              _ = _ := mul_one _
      _ = N₁.card * (m * (1 + 2 * t) * W) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * t) ^ 4 * (m * (1 + 2 * t) * W) := by gcongr
      _ = _ := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add h3 h2).trans_eq ?_)
  ring

end FurtherProofs.ContactClass.Stein
