/-
The parameters of the two families at classical values and at fusion parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Classical
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionUnique

/-!
# Parameters of the families

* `TubaWenzl.classicalValue_iff`: the classical values as units.
* `TubaWenzl.exists_loop_of_isFusionParameter`: at a fusion parameter of a label set the loop
  value of the family of the column bound does not vanish.
-/

namespace TubaWenzl

/-- The classical values as units. -/
theorem classicalValue_iff {q : ℂˣ} :
    IsClassicalValue (q : ℂ) ↔ q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : ℂ) := by
  rw [IsClassicalValue, ← Units.val_eq_one, ← Units.val_inj (a := q) (b := -1), Units.val_neg,
    Units.val_one]

/-- At a fusion parameter the family of the column bound has a nonzero loop value, `q` being a
unit with `q ^ 2 ≠ 1`. -/
theorem exists_loop_of_isFusionParameter {o o' : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) {q : ℂ}
    (h : IsFusionParameter (labelSet o o' N M) q (familyValue o N q)) :
    ∃ qu : ℂˣ, (qu : ℂ) = q ∧ (qu : ℂ) ^ 2 ≠ 1 ∧ (o = true → 1 + qInt qu (N - 1) ≠ 0) ∧
      (o = false → 1 - qInt qu (2 * N + 1) ≠ 0) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨l, hl, hb, -⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := isFusionParameter_iff.1 h
  have hl1 : 1 < l := by
    cases o
    · exact lt_of_le_of_lt (by omega) hb.1
    · exact lt_of_lt_of_le (by omega) hb.2.1
  have hq2 : q ^ 2 ≠ 1 := hl.ne_one hl1
  have hq : q ≠ 0 := fun h0 => by
    have h1 := hl.pow_eq_one
    rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hz : q - q⁻¹ ≠ 0 := fun e => hq2 (by
    rw [sq, ← mul_inv_cancel₀ hq]
    linear_combination q * e)
  refine ⟨Units.mk0 q hq, rfl, hq2, ?_, ?_⟩
  · rintro rfl e
    have he := qInt_mul_sub (q := Units.mk0 q hq) (N - 1)
    rw [Units.val_mk0, inv_pow] at he
    refine hd ?_
    simp only [familyValue]
    rw [← he, mul_div_cancel_right₀ _ hz, add_comm, e]
  · rintro rfl e
    have he := qInt_mul_sub (q := Units.mk0 q hq) (2 * N + 1)
    rw [Units.val_mk0, inv_pow] at he
    refine hd ?_
    simp only [familyValue]
    rw [show -q ^ (2 * N + 1) - (-q ^ (2 * N + 1))⁻¹ =
        -qInt (Units.mk0 q hq) (2 * N + 1) * (q - q⁻¹) by rw [neg_mul, he, inv_neg]; ring,
      mul_div_cancel_right₀ _ hz, add_comm, ← sub_eq_add_neg, e]

end TubaWenzl
