/-
The strands that follow a braid word in blocks rest where a block begins.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksClosure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots

/-!
# The strands at the beginning of a block

The half turn of a letter takes a third of its block and stays away from the ends of the block.  So
all strands rest near the beginning of each block, whatever the letters are.

## Main result

* `KnotContact.Thin.Blocks.turn_strandAt_of_dvd`
-/

open Set

noncomputable section

namespace KnotContact.Thin.Blocks

open Braid

variable {n : ℕ} {δ : ℝ}

/-- Near the beginning of a block the strands are in their slots. -/
private theorem turn_eq_slot (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (hβ : 0 < β.length)
    {j : ℕ} (hj : j < 2 * β.length) {τ : ℝ} (hτ : |β.length * (τ / Real.pi) - j| ≤ 1 / 6)
    (k : Fin n) : β.turn δ k τ = (β.slot j k).val := by
  have hM : (1 : ℝ) ≤ β.length := by exact_mod_cast hβ
  have hpi := Real.pi_pos
  have hj' : (j : ℝ) + 1 ≤ 2 * β.length := by exact_mod_cast hj
  have hτ' := abs_le.1 hτ
  obtain h | h := lt_or_ge τ 0
  · have h3 : β.length * (τ / Real.pi) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos h hpi)
    obtain rfl : j = 0 := Nat.lt_one_iff.1 (by
      exact_mod_cast (by linarith [hτ'.1] : (j : ℝ) < 1))
    have h4 : -1 ≤ τ / Real.pi := by
      have h5 : -(1 / 6) ≤ β.length * (τ / Real.pi) := by simpa using hτ'.1
      nlinarith [div_neg_of_neg_of_pos h hpi]
    have h5 : -Real.pi ≤ τ := by
      rw [le_div_iff₀ hpi] at h4
      linarith
    obtain ⟨l, rfl⟩ := (β.slot β.length).surjective k
    rw [← turn_add_two_pi, turn_of_mem_Icc hδ _ _ ⟨by linarith, by linarith⟩, place_of_length_le]
    · rfl
    · rw [add_div, mul_div_cancel_right₀ _ hpi.ne']
      nlinarith
  · have h1 : τ ≤ 2 * Real.pi := by
      rw [← div_le_iff₀ hpi]
      by_contra! h2
      nlinarith [hτ'.2]
    rw [turn_of_mem_Icc hδ _ _ ⟨h, h1⟩]
    set t := β.length * (τ / Real.pi) with ht
    have ht0 : 0 ≤ t := by positivity
    obtain h2 | h2 := lt_or_ge t j
    · obtain _ | i := j
      · exact absurd ht0 (not_le.2 (by simpa using h2))
      · push_cast at h2 hτ'
        rw [place, (Nat.floor_eq_iff ht0).2 ⟨by linarith, h2⟩, Int.fract,
          show ⌊t⌋ = i from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
          slot_succ]
        obtain _ | a := β.getD i none
        exacts [rfl, halfTurn_of_one_le a _ (by push_cast; linarith [hδ.2])]
    · rw [place, (Nat.floor_eq_iff ht0).2 ⟨h2, by linarith⟩, Int.fract,
        show ⌊t⌋ = j from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      obtain _ | a := β.getD j none
      exacts [rfl, halfTurn_of_nonpos a _ (by push_cast; linarith [hδ.1])]

/-- **Where a block begins all strands rest**, at their numbers. -/
theorem turn_strandAt_of_dvd (hδ : δ ∈ Icc (1 / 2) (3 / 2)) {β : Blocks n} {M : ℕ} (hM : 0 < M)
    (hβ : β.length = M) {q l : ℕ} (hq : 6 * (l + 2) ≤ q) {s : ZMod (2 * (M * q))} (hs : q ∣ s.val)
    {θ : ℝ} (hθ : |θ - wideAngle s| ≤ l * Real.pi / (M * q : ℕ)) (i : Fin n) :
    β.turn δ (β.strandAt q s i) (θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ))) =
      i.val := by
  subst hβ
  have hpi := Real.pi_pos
  have hM' : (0 : ℝ) < β.length := by exact_mod_cast hM
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hq0 : 6 * ((l : ℝ) + 2) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q := by linarith
  have hq2 : 0 < q := by exact_mod_cast hq1
  have : NeZero (2 * (β.length * q)) := ⟨by positivity⟩
  obtain ⟨j, hj⟩ := hs
  have h1 : j < 2 * β.length := by
    by_contra! h1
    have h2 := ZMod.val_lt s
    nlinarith
  have h2 : (s.val : ℝ) = q * j := by exact_mod_cast hj
  set τ := θ - Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) with hτ
  have h3 : |β.length * (τ / Real.pi) - j| ≤ 1 / 6 := by
    have e : β.length * (τ / Real.pi) - j =
        β.length / Real.pi * (τ - wideAngle s) + 1 / q := by
      rw [wideAngle, h2]
      push_cast
      field_simp
      ring
    have h4 : |τ - wideAngle s| ≤ (l + 1) * (Real.pi / (β.length * q : ℕ)) := by
      have h5 : τ - wideAngle s = θ - wideAngle s -
        Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) := by rw [hτ]; ring
      have h6 : |Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))| ≤
          Real.pi / (β.length * q : ℕ) := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (β.length * q : ℕ))]
        exact div_le_div₀ hpi.le ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi]))
          (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) (β.length * q)])
      rw [h5, add_one_mul, ← mul_div_assoc]
      exact (abs_sub _ _).trans (add_le_add hθ h6)
    have h5 : |β.length / Real.pi * (τ - wideAngle s)| ≤ (l + 1) / q := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      push_cast
      field_simp
    have h6 : (l + 1) / (q : ℝ) + 1 / q ≤ 1 / 6 := by
      rw [← add_div, div_le_div_iff₀ hq1 (by norm_num)]
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h5 (abs_of_pos (by positivity)).le).trans h6)
  rw [turn_eq_slot hδ β hM h1 h3, strandAt, hj, Nat.mul_div_cancel_left _ hq2, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]

end KnotContact.Thin.Blocks

end
