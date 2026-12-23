/-
The triples of parameters with the same eigenvalues.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledMarks
import Mathlib.Tactic.FieldSimp

/-!
# Parameters with the same eigenvalues

The eigenvalues `γ q`, `-γ q⁻¹`, `γ r⁻¹` determine `q`, `r` and `γ` up to a common sign. In both
families `r = ε q ^ n` and `d = 1 + ε [n]` for a sign `ε` and an exponent `n`.

* `TubaWenzl.exists_allowed_triple`: a triple of either family as one with `γ = 1` or `γ = i`.
* `TubaWenzl.loop_eq_of_eigenvalues_eq`: the loop value `γ ^ 2 d` is fixed by the eigenvalues.
-/

namespace TubaWenzl

/-- The condition `q = ±1` or `q` not a root of unity for `-q`. -/
theorem neg_one_or_not_isOfFinOrder {q : ℂ} (h : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q) :
    -q = 1 ∨ -q = -1 ∨ ¬IsOfFinOrder (-q) := by
  rcases h with rfl | rfl | h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · refine Or.inr (Or.inr fun hf => h ?_)
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, ?_⟩
    rw [pow_mul, ← neg_sq q, ← pow_mul, mul_comm, pow_mul, e, one_pow]

/-- A triple with `r = ε q ^ n` and `γ ^ 4 = 1` as one with `γ = 1` or `γ = i`; the sign of `r`
changes only for even `n`. -/
theorem exists_allowed_triple (n : ℕ) {ε : ℂ} (hε : ε ≠ 0) {q : ℂˣ} {γ : ℂ}
    (hq : (q : ℂ) = 1 ∨ (q : ℂ) = -1 ∨ ¬IsOfFinOrder (q : ℂ)) (hγ : γ ^ 4 = 1) :
    ∃ q' r' γ' : ℂ, (q' ≠ 0 ∧ r' ≠ 0 ∧ (γ' = 1 ∨ γ' = Complex.I) ∧
        (q' = 1 ∨ q' = -1 ∨ ¬IsOfFinOrder q') ∧
        (r' = ε * q' ^ n ∨ Even n ∧ r' = -(ε * q' ^ n))) ∧
      γ' * q' = γ * q ∧ -γ' * q'⁻¹ = -γ * (q : ℂ)⁻¹ ∧
      γ' * r'⁻¹ = γ * (ε * (q : ℂ) ^ n)⁻¹ := by
  obtain ⟨s, hs, hsγ⟩ := exists_normalised_sign hγ
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨s * q, s * (ε * (q : ℂ) ^ n), s * γ, ⟨mul_ne_zero hs0 hq0,
    mul_ne_zero hs0 (mul_ne_zero hε (pow_ne_zero _ hq0)), hsγ, ?_, ?_⟩, ?_⟩
  · rcases hs with rfl | rfl
    · rwa [one_mul]
    · rw [neg_one_mul]; exact neg_one_or_not_isOfFinOrder hq
  · rcases hs with rfl | rfl
    · exact Or.inl (by rw [one_mul, one_mul])
    · rcases n.even_or_odd with h | h
      · exact Or.inr ⟨h, by rw [neg_one_mul, neg_one_mul, h.neg_pow]⟩
      · exact Or.inl (by rw [neg_one_mul, neg_one_mul, h.neg_pow, mul_neg])
  · rcases hs with rfl | rfl <;> simp [mul_comm]

/-- Triples of one family with the same eigenvalues have the same `γ ^ 2 d`. -/
theorem loop_eq_of_eigenvalues_eq (n : ℕ) {ε : ℂ} (hε : ε ≠ 0) {q q' : ℂˣ} {γ γ' : ℂ}
    (hγ : γ ≠ 0) (ha : γ * q = γ' * q') (hb : -γ * (q : ℂ)⁻¹ = -γ' * (q' : ℂ)⁻¹)
    (hc : γ * (ε * (q : ℂ) ^ n)⁻¹ = γ' * (ε * (q' : ℂ) ^ n)⁻¹) :
    γ' ^ 2 * (1 + ε * qInt q' n) = γ ^ 2 * (1 + ε * qInt q n) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hq0' : (q' : ℂ) ≠ 0 := q'.ne_zero
  have h2 : γ' ^ 2 = γ ^ 2 := by
    field_simp at hb
    apply mul_left_cancel₀ hq0'
    linear_combination γ * hb - γ' * ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
  · rw [Units.ext (mul_left_cancel₀ hγ ha)]
  · have hqq : q' = -q := by
      apply Units.ext
      rw [Units.val_neg]
      apply mul_left_cancel₀ hγ
      linear_combination ha
    subst hqq
    rw [qInt_neg]
    have h1 : (-1 : ℂ) ^ n = -1 := by
      rw [Units.val_neg, neg_pow] at hc
      field_simp at hc
      rcases neg_one_pow_eq_or ℂ n with e | e <;> rw [e] at hc
      · exact absurd hc (by norm_num)
      · exact e
    rw [h1]
    ring

end TubaWenzl
