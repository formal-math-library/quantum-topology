import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.WitnessLobes

/-!
# The turn and the sign of a curl

## Main results

* `Published2.PlaneCurl.localWrithe_eq_one_iff`: the sign of the crossing of a curl in terms of the
  turn of its loop.
* `Published2.PlaneCurl.kind_of_addsKink_lobeDiagram`: a curl that leads from a certain circle with
  one curl to the one with two curls turns clockwise.
-/

namespace Published2.PlaneCurl

open Diagram PlaneDiagram

/-- The sign of the crossing of a curl in terms of the turn of the loop and the passage that comes
first. -/
theorem localWrithe_eq_one_iff {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {a b s t : ℝ}
    (h : AddsKink D D' c r i a b s t) : D'.localWrithe (D' i s) = 1 ↔
      (D'.IsOver i s ↔ ¬ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0) := by
  have hne : planeDet (deriv (D' i) s) (deriv (D' i) t) ≠ 0 :=
    D'.planeDet_deriv_ne_zero h.apply_eq fun hsame =>
      h.lt.ne (eq_of_sameParam_of_mem_Icc h.lt_add_two_pi (Set.Ioo_subset_Icc_self h.mem_Ioo.1)
        (Set.Ioo_subset_Icc_self h.mem_Ioo.2) hsame)
  rw [h.localWrithe_apply, not_lt, hne.symm.le_iff_lt]
  split_ifs with h1 <;> simp [h1]

open Witness in
/-- A curl that is added to the narrow circle with a curl at the bottom, to give the one with two
curls, turns clockwise, and its strand passes over first exactly if `r₁` is true. -/
theorem kind_of_addsKink_lobeDiagram {r₁ r₂ : Bool} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin 1} {a b s t : ℝ}
    (h : AddsKink (lobeDiagram false true r₁ r₂) (lobeDiagram true true r₁ r₂) c r i a b s t) :
    0 < planeDet (deriv (lobeDiagram true true r₁ r₂ i) s)
        (deriv (lobeDiagram true true r₁ r₂ i) t) ∧
      ((lobeDiagram true true r₁ r₂).IsOver i s ↔ r₁ = true) := by
  have hlen : b - a < 2 * Real.pi := by linarith [h.lt_add_two_pi]
  have hs := Set.Ioo_subset_Icc_self h.mem_Ioo.1
  have ht := Set.Ioo_subset_Icc_self h.mem_Ioo.2
  have hD : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u < v → Real.sin u = Real.sin v →
      Real.cos u = -Real.cos v → Real.sin u ≠ -1 / 2 := fun u hu v hv huv h1 h2 h3 =>
    (Set.ext_iff.1 h.2.1 (u, v)).1 ⟨hu, hv, huv,
      (lobeDiagram_eq_iff_of_mem false true r₁ r₂ i i hlen hu hv huv).2 ⟨h1, h2, Or.inr ⟨rfl, h3⟩⟩⟩
  obtain ⟨h1, h2, h3⟩ :=
    (lobeDiagram_eq_iff_of_mem true true r₁ r₂ i i hlen hs ht h.lt).1 h.apply_eq
  have h4 : Real.sin s = 1 / 2 := (h3.resolve_right fun h5 => hD s hs t ht h.lt h1 h2 h5.2).2
  have hc2 : Real.cos s ^ 2 = 3 / 4 := by
    have := Real.sin_sq_add_cos_sq s
    rw [h4] at this
    linarith
  have hcos : 0 < Real.cos s := by
    by_contra! hn
    have hn' : Real.cos s < 0 := hn.lt_of_ne fun h0 => by rw [h0] at hc2; norm_num at hc2
    -- the other curl would lie on the arc
    have hst : s + Real.pi ≤ t := by
      by_contra! hlt
      have h5 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h.lt) (by linarith)
      rw [Real.sin_sub, ← h1, h4, h2] at h5
      rw [h2] at hn'
      linarith
    have hp := Real.pi_pos
    have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcs : Real.cos s = -(Real.sqrt 3 / 2) := by
      have : (Real.cos s - Real.sqrt 3 / 2) * (Real.cos s + Real.sqrt 3 / 2) = 0 := by
        nlinarith
      rcases mul_eq_zero.1 this with h6 | h6
      · linarith [Real.sqrt_nonneg 3]
      · linarith
    refine hD (s + Real.pi / 3) ⟨by linarith [hs.1], by linarith [ht.2]⟩ (s + Real.pi)
      ⟨by linarith [hs.1], by linarith [ht.2]⟩ (by linarith) ?_ ?_ ?_
    · rw [Real.sin_add, Real.sin_add_pi, Real.sin_pi_div_three, Real.cos_pi_div_three, h4, hcs]
      nlinarith
    · rw [Real.cos_add, Real.cos_add_pi, Real.sin_pi_div_three, Real.cos_pi_div_three, h4, hcs]
      ring
    · rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three, h4, hcs]
      nlinarith
  refine ⟨?_, ?_⟩
  · have h5 : planeDet (deriv (lobeDiagram true true r₁ r₂ i) s)
        (deriv (lobeDiagram true true r₁ r₂ i) t) = 2 * Real.cos t ^ 3 *
          deriv (lobeProfile true true) (Real.sin t) :=
      planeDet_deriv_profCurve (contDiff_lobeProfile true true) h1 h2
        ((lobeProfile_eq_zero_iff true true).2 (Or.inl ⟨rfl, h4⟩))
    have h6 : Real.cos t = -Real.cos s := by rw [h2, neg_neg]
    rw [h5, ← h1, h4, deriv_lobeProfile, deriv_kinkProfile_half, h6]
    have := pow_pos hcos 3
    nlinarith
  · rw [lobeDiagram_isOver_iff, h4]
    cases r₁ <;> norm_num [boolSign, hcos, hcos.le]

end Published2.PlaneCurl
