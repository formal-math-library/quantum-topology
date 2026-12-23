/-
The strands of a surgery curve over one level of the band of the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProfiles

/-!
# Neighbouring strands at a level

A level off the slots is crossed by `|n|` consecutive strands of the curve of slope `n / q`.  The
crossings are in the order of the strands along the radius, none between two neighbours, and
their slopes have one sign.  These are the pairs of generators whose labels differ by one.

## Main results

* `FarFloer.Cosmetic.exists_consecutive_strands`: the `|n|` strands.
* `FarFloer.Cosmetic.eq_or_eq_succ_of_mem_uIcc`: no strand between two neighbours.
* `FarFloer.Cosmetic.deriv_turnLevel_neg`, `deriv_turnLevel_pos`: the sign of the slopes.
-/

open Set Real KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

variable {q : ℕ} {n : ℤ} {ε b x : ℝ}

/-- A number off the slots lies between two consecutive ones. -/
theorem exists_slotLevel_lt_lt (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hx : ∀ j, x ≠ b + slotLevel q ε j) :
    ∃ K : ℤ, b + slotLevel q ε K < x ∧ x < b + slotLevel q ε (K + 1) := by
  classical
  have hper : ∀ l : ℤ, slotLevel q ε (l * q) = l * (2 * π) := fun l => by
    have h := slotLevel_add_mul hq ε 0 l
    simpa [slotLevel] using h
  obtain ⟨A, hA⟩ := exists_int_gt ((x - b) / (2 * π))
  obtain ⟨B, hB⟩ := exists_int_lt ((x - b) / (2 * π))
  rw [div_lt_iff₀ two_pi_pos] at hA
  rw [lt_div_iff₀ two_pi_pos] at hB
  have hP : ∃ j : ℤ, b + slotLevel q ε j < x := ⟨B * q, by rw [hper]; linarith⟩
  obtain ⟨K, hK, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j => b + slotLevel q ε j < x)
    ⟨A * q, fun j hj => not_lt.1 fun hlt => by
      have := strictMono_slotLevel hq hε hεq hlt
      rw [hper] at this
      linarith⟩ hP
  refine ⟨K, hK, (lt_trichotomy x (b + slotLevel q ε (K + 1))).elim id fun h => ?_⟩
  rcases h with h | h
  · exact absurd h (hx _)
  · have := hmax _ h
    omega

/-- **`|n|` consecutive strands cross a level off the slots.** -/
theorem exists_consecutive_strands (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hx : ∀ j, x ≠ b + slotLevel q ε j) :
    ∃ J : ℤ, ∀ k : ℕ, k < n.natAbs →
      ∃ θ ∈ Ioo (5 / 8 : ℝ) (3 / 4), b + turnLevel q n ε (J + k) θ = x := by
  obtain ⟨K, hK, hK'⟩ := exists_slotLevel_lt_lt hq hε hεq hx
  have hm := (strictMono_slotLevel hq hε hεq).monotone
  refine ⟨if 0 ≤ n then K + 1 else K + n + 1, fun k hk => ?_⟩
  set j := (if 0 ≤ n then K + 1 else K + n + 1) + k with hj
  have hbetween : x ∈ uIcc (b + turnLevel q n ε j (5 / 8)) (b + turnLevel q n ε j (3 / 4)) := by
    rw [turnLevel_of_le le_rfl, turnLevel_of_ge le_rfl, mem_uIcc]
    rcases le_or_gt 0 n with hn | hn
    · rw [if_pos hn] at hj
      refine Or.inr ⟨?_, ?_⟩
      · linarith [hm (show j - n ≤ K by omega)]
      · linarith [hm (show K + 1 ≤ j by omega)]
    · rw [if_neg (not_le.2 hn)] at hj
      refine Or.inl ⟨?_, ?_⟩
      · linarith [hm (show j ≤ K by omega)]
      · linarith [hm (show K + 1 ≤ j - n by omega)]
  obtain ⟨θ, hθ, he⟩ := intermediate_value_uIcc
    (f := fun θ => b + turnLevel q n ε j θ)
    (continuous_const.add contDiff_turnLevel.continuous).continuousOn hbetween
  rw [uIcc_of_le (by norm_num)] at hθ
  refine ⟨θ, ⟨hθ.1.lt_of_ne fun h => hx j ?_, hθ.2.lt_of_ne fun h => hx (j - n) ?_⟩, he⟩
  · simp only [← he, ← h, turnLevel_of_le le_rfl]
  · simp only [← he, h, turnLevel_of_ge le_rfl]

/-- For a positive numerator the strands descend. -/
theorem antitone_turnLevel (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : 0 ≤ n) (j : ℤ) :
    Antitone (turnLevel q n ε j) := fun θ θ' h => by
  have h1 := (strictMono_slotLevel hq hε hεq).monotone (show j - n ≤ j by omega)
  have h2 : smoothStep (5 / 8) (3 / 4) θ ≤ smoothStep (5 / 8) (3 / 4) θ' :=
    monotone_smoothStep (by norm_num) h
  simp only [turnLevel]
  nlinarith

/-- For a negative numerator they ascend. -/
theorem monotone_turnLevel (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : n ≤ 0) (j : ℤ) :
    Monotone (turnLevel q n ε j) := fun θ θ' h => by
  have h1 := (strictMono_slotLevel hq hε hεq).monotone (show j ≤ j - n by omega)
  have h2 : smoothStep (5 / 8) (3 / 4) θ ≤ smoothStep (5 / 8) (3 / 4) θ' :=
    monotone_smoothStep (by norm_num) h
  simp only [turnLevel]
  nlinarith

/-- **No strand between two neighbours**: a strand crossing the level between the crossings of
`j` and `j + 1` is one of them. -/
theorem eq_or_eq_succ_of_mem_uIcc (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) {j k : ℤ}
    {θ θ' η : ℝ} (hθ : turnLevel q n ε j θ = x) (hθ' : turnLevel q n ε (j + 1) θ' = x)
    (hη : turnLevel q n ε k η = x) (h : η ∈ uIcc θ θ') : k = j ∨ k = j + 1 := by
  have hlt : ∀ {i i' : ℤ}, i < i' → ∀ y, turnLevel q n ε i y < turnLevel q n ε i' y :=
    fun hi y => by linarith [turnLevel_add_le (n := n) (θ := y) hq hε hεq hi]
  by_contra hne
  rcases le_or_gt 0 n with hn | hn
  · have anti : ∀ {i i' : ℤ}, i < i' → ∀ {y y'}, turnLevel q n ε i y = x →
        turnLevel q n ε i' y' = x → y < y' := fun {i i'} hi {y y'} e e' => not_le.1 fun hy => by
      linarith [antitone_turnLevel hq hε hεq hn i hy, hlt hi y']
    rw [uIcc_of_le (anti (lt_add_one j) hθ hθ').le] at h
    rcases lt_or_gt_of_ne (fun e => hne (Or.inl e)) with hk | hk
    · linarith [anti hk hη hθ, h.1]
    · linarith [anti (show j + 1 < k by omega) hθ' hη, h.2]
  · have mono : ∀ {i i' : ℤ}, i < i' → ∀ {y y'}, turnLevel q n ε i y = x →
        turnLevel q n ε i' y' = x → y' < y := fun {i i'} hi {y y'} e e' => not_le.1 fun hy => by
      linarith [monotone_turnLevel hq hε hεq hn.le i hy, hlt hi y']
    rw [uIcc_of_ge (mono (lt_add_one j) hθ hθ').le] at h
    rcases lt_or_gt_of_ne (fun e => hne (Or.inl e)) with hk | hk
    · linarith [mono hk hη hθ, h.2]
    · linarith [mono (show j + 1 < k by omega) hθ' hη, h.1]

/-- For a positive numerator a crossing in the zone of the turns has negative slope. -/
theorem deriv_turnLevel_neg (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : 0 < n) (j : ℤ)
    {θ : ℝ} (hθ : θ ∈ Ioo (5 / 8 : ℝ) (3 / 4)) : deriv (turnLevel q n ε j) θ < 0 := by
  have e : HasDerivAt (turnLevel q n ε j) (-((slotLevel q ε j - slotLevel q ε (j - n)) *
      deriv (smoothStep (5 / 8) (3 / 4)) θ)) θ :=
    (((contDiff_smoothStep _ _).differentiable (by simp) θ).hasDerivAt.const_mul _).const_sub _
  rw [e.deriv]
  exact neg_neg_of_pos (mul_pos (sub_pos.2 (strictMono_slotLevel hq hε hεq (by omega)))
    (deriv_smoothStep_pos hθ.1 hθ.2))

/-- For a negative numerator it has positive slope. -/
theorem deriv_turnLevel_pos (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : n < 0) (j : ℤ)
    {θ : ℝ} (hθ : θ ∈ Ioo (5 / 8 : ℝ) (3 / 4)) : 0 < deriv (turnLevel q n ε j) θ := by
  have e : HasDerivAt (turnLevel q n ε j) (-((slotLevel q ε j - slotLevel q ε (j - n)) *
      deriv (smoothStep (5 / 8) (3 / 4)) θ)) θ :=
    (((contDiff_smoothStep _ _).differentiable (by simp) θ).hasDerivAt.const_mul _).const_sub _
  rw [e.deriv]
  exact neg_pos.2 (mul_neg_of_neg_of_pos (sub_neg.2 (strictMono_slotLevel hq hε hεq (by omega)))
    (deriv_smoothStep_pos hθ.1 hθ.2))

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
