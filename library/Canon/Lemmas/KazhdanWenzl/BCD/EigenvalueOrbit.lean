/-
The eigenvalues of a braiding of orthogonal or symplectic type from monoidal invariants.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The eigenvalues are determined by three monoidal invariants up to four symmetries

A braiding with the eigenvalues `γ q`, `-γ q⁻¹`, `γ r⁻¹` on the square of a self-dual object
with loop value `d` satisfies the equations `TubaWenzl.InvariantEquations` with two further
scalars `G`, `H` that depend on the monoidal structure alone.
`TubaWenzl.InvariantEquations.orbit` shows that, when `r` is up to sign a power `q ^ n` of a `q`
that is not a root of unity, these three invariants determine the eigenvalues up to a common
sign and a common inversion. This replaces the argument in the proof of Theorem 9.3 of Tuba
and Wenzl, which needs neither a twist nor the representation theory of Hecke algebras.
-/

namespace TubaWenzl

/-- The equations between the parameters `q`, `r`, `γ` of the eigenvalues of a braiding and the
monoidal invariants `d`, `G`, `H`. -/
structure InvariantEquations (q r γ d G H : ℂ) : Prop where
  q_ne : q ≠ 0
  r_ne : r ≠ 0
  gamma_pow : γ ^ 4 = 1
  add_ne : q + q⁻¹ ≠ 0
  loop : (γ ^ 2 * d - 1) * (q - q⁻¹) = r - r⁻¹
  first : G * (q + q⁻¹) = (γ ^ 2 * d - 1) * (r + r⁻¹)
  second : H * (q + q⁻¹) ^ 2 = 2 * (γ ^ 2 * d - 1) ^ 2 + r ^ 2 + r⁻¹ ^ 2

namespace InvariantEquations

variable {q r γ d G H : ℂ} (h : InvariantEquations q r γ d G H)
include h

/-- The invariant `H` in terms of the eigenvalues and the loop value. -/
theorem second_sub :
    (H - (γ ^ 2 * d - 1) ^ 2) * (q + q⁻¹) ^ 2 = 2 * (1 - (γ ^ 2 * d - 1) ^ 2) := by
  have hl := h.loop
  have hh := h.second
  have := h.q_ne
  have := h.r_ne
  generalize γ ^ 2 * d - 1 = L at hl hh ⊢
  have hl2 : (L * (q - q⁻¹)) ^ 2 = (r - r⁻¹) ^ 2 := by rw [hl]
  linear_combination hh - hl2 + (-4 * L ^ 2) * mul_inv_cancel₀ h.q_ne +
    2 * mul_inv_cancel₀ h.r_ne

/-- The square of `G` in terms of `H` and the loop value. -/
theorem first_sq :
    G ^ 2 = (γ ^ 2 * d - 1) ^ 2 * (2 * H - (γ ^ 2 * d - 1) ^ 2) := by
  have hl := h.loop
  have hh := h.second
  have hg := h.first
  apply mul_right_cancel₀ (pow_ne_zero 2 h.add_ne)
  have hs := h.second_sub
  generalize γ ^ 2 * d - 1 = L at hl hh hg hs ⊢
  have hg2 : (G * (q + q⁻¹)) ^ 2 = (L * (r + r⁻¹)) ^ 2 := by rw [hg]
  linear_combination hg2 - L ^ 2 * hh - L ^ 2 * hs +
    2 * L ^ 2 * mul_inv_cancel₀ h.r_ne

end InvariantEquations

/-- A complex number squaring to one is one or minus one. -/
private theorem sq_eq_one_cases {x : ℂ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := sq_eq_one_iff.1 h

/-- A positive power of an element of infinite order times a sign is no sign. -/
private theorem sign_mul_pow_ne {q σ τ : ℂ} (hq : ¬IsOfFinOrder q) (hσ : σ ^ 2 = 1)
    (hτ : τ ^ 2 = 1) {i : ℕ} (hi : 0 < i) : σ * q ^ i ≠ τ := by
  intro e
  refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * i, by omega, ?_⟩)
  have e2 : (σ * q ^ i) ^ 2 = τ ^ 2 := by rw [e]
  rw [mul_comm 2 i, pow_mul]
  linear_combination e2 - (q ^ i) ^ 2 * hσ + hτ

/-- **The monoidal invariants determine the eigenvalues up to sign and inversion.** -/
theorem InvariantEquations.orbit {q r γ q' r' γ' d G H : ℂ}
    (h : InvariantEquations q r γ d G H) (h' : InvariantEquations q' r' γ' d G H)
    (hq : ¬IsOfFinOrder q) {n : ℕ} (hn : 2 ≤ n) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1)
    (h3 : n = 3 → σ = 1) (hr : r = σ * q ^ n) (hr' : r' = σ' * q' ^ n) :
    γ' * q' = γ * q ∧ -γ' * q'⁻¹ = -γ * q⁻¹ ∧ γ' * r'⁻¹ = γ * r⁻¹ ∨
      γ' * q' = (γ * q)⁻¹ ∧ -γ' * q'⁻¹ = (-γ * q⁻¹)⁻¹ ∧ γ' * r'⁻¹ = (γ * r⁻¹)⁻¹ ∨
        γ' * q' = -(γ * q) ∧ -γ' * q'⁻¹ = -(-γ * q⁻¹) ∧ γ' * r'⁻¹ = -(γ * r⁻¹) ∨
          γ' * q' = -(γ * q)⁻¹ ∧ -γ' * q'⁻¹ = -(-γ * q⁻¹)⁻¹ ∧ γ' * r'⁻¹ = -(γ * r⁻¹)⁻¹ := by
  have hq0 := h.q_ne
  have hr0 := h.r_ne
  have hq'0 := h'.q_ne
  have hr'0 := h'.r_ne
  have hroot := fun {σ τ : ℂ} (a : σ ^ 2 = 1) (b : τ ^ 2 = 1) {i : ℕ} (c : 0 < i) =>
    sign_mul_pow_ne (q := q) hq a b c
  have hm1 : (-1 : ℂ) ^ 2 = 1 := neg_one_sq
  have hσn : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  have hl := h.loop
  have hl' := h'.loop
  -- the loop value does not make `r` equal to `±q` or `±q⁻¹`
  have hL : (γ ^ 2 * d - 1) ^ 2 ≠ 1 := by
    intro e
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases sq_eq_one_cases e with e | e <;> rw [e] at hl
    · have : (r - q) * (r * q + 1) = 0 := by field_simp at hl; linear_combination -hl
      rcases mul_eq_zero.1 this with e | e
      · refine hroot hσ (one_pow 2) (i := m) (by omega) (mul_right_cancel₀ hq0 ?_)
        rw [hr, pow_succ] at e
        linear_combination e
      · refine hroot hσ hm1 (i := m + 2) (by omega) ?_
        rw [hr] at e
        linear_combination e
    · have : (r + q) * (r * q - 1) = 0 := by field_simp at hl; linear_combination -hl
      rcases mul_eq_zero.1 this with e | e
      · refine hroot hσ hm1 (i := m) (by omega) (mul_right_cancel₀ hq0 ?_)
        rw [hr, pow_succ] at e
        linear_combination e
      · refine hroot hσ (one_pow 2) (i := m + 2) (by omega) ?_
        rw [hr] at e
        linear_combination e
  -- the squares of `γ` and `γ'` agree
  have hγ : γ' ^ 2 = γ ^ 2 := by
    have hg : (γ' ^ 2 - γ ^ 2) * (γ' ^ 2 + γ ^ 2) = 0 := by
      linear_combination h'.gamma_pow - h.gamma_pow
    rcases mul_eq_zero.1 hg with e | e
    · exact sub_eq_zero.1 e
    · exfalso
      have hd : γ ^ 2 * d ≠ 0 := fun z => hL (by rw [z]; norm_num)
      have eG := h'.first_sq
      rw [show γ' ^ 2 * d = -(γ ^ 2 * d) by linear_combination d * e, h.first_sq] at eG
      have eS := h.second_sub
      generalize γ ^ 2 * d = D at hl hd eG eS
      have eH : H = D ^ 2 + 1 := by
        apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) hd)
        linear_combination (-1 / 2 : ℂ) * eG
      have eD : (q + q⁻¹) ^ 2 = 2 - D := by
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
        linear_combination eS - (q + q⁻¹) ^ 2 * eH
      have e3 : (r + q ^ 3) * (r * q ^ 3 - 1) = 0 := by
        have : r - r⁻¹ = -(q ^ 3 - q⁻¹ ^ 3) := by
          linear_combination -hl + (q - q⁻¹) * eD - (q - q⁻¹) * mul_inv_cancel₀ hq0
        field_simp at this
        linear_combination this
      rcases mul_eq_zero.1 e3 with e | e
      · rw [hr] at e
        rcases lt_trichotomy n 3 with hn3 | rfl | hn3
        · obtain rfl : n = 2 := by omega
          refine hroot (σ := 1) (τ := -σ) (one_pow 2) hσn (i := 1) one_pos
            (mul_right_cancel₀ (pow_ne_zero 2 hq0) ?_)
          linear_combination e
        · rw [h3 rfl] at e
          exact pow_ne_zero 3 hq0 (by linear_combination e / 2)
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          refine hroot hσ hm1 (i := m) (by omega) (mul_right_cancel₀ (pow_ne_zero 3 hq0) ?_)
          rw [pow_add] at e
          linear_combination e
      · refine hroot hσ (one_pow 2) (i := n + 3) (by omega) ?_
        rw [hr] at e
        linear_combination e
  rw [hγ] at hl'
  have hs := h'.second_sub
  rw [hγ] at hs
  have hss : (q' + q'⁻¹) ^ 2 = (q + q⁻¹) ^ 2 := by
    have hne : H - (γ ^ 2 * d - 1) ^ 2 ≠ 0 := by
      intro e
      exact hL (by linear_combination (-1 / 2 : ℂ) * (q + q⁻¹) ^ 2 * e + (1 / 2 : ℂ) * h.second_sub)
    exact mul_left_cancel₀ hne (hs.trans h.second_sub.symm)
  -- the four possibilities for `q'`, and with them those for `r'`
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ q' + q'⁻¹ = ε * (q + q⁻¹) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with e | e
    · exact ⟨1, one_pow 2, by rw [e, one_mul]⟩
    · exact ⟨-1, hm1, by rw [e, neg_one_mul]⟩
  have hεn : (ε ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hε, one_pow]
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧ γ' = τ * γ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hγ with e | e
    · exact ⟨1, .inl rfl, by rw [e, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [e, neg_one_mul]⟩
  have hγ0 : γ ≠ 0 := fun z => by simpa [z] using h.gamma_pow
  have hε0 : ε ≠ 0 := fun z => by simp [z] at hε
  have hqq : (q' - ε * q) * (q' * q - ε) = 0 := by
    field_simp at hε'
    linear_combination hε' + q * hε
  rcases mul_eq_zero.1 hqq with e | e
  · obtain rfl : q' = ε * q := sub_eq_zero.1 e
    have hrr : (r' - ε * r) * (r' * r + ε) = 0 := by
      have : r' - r'⁻¹ = ε * (r - r⁻¹) := by
        rw [← hl', ← hl, mul_inv, inv_eq_of_mul_eq_one_right (show ε * ε = 1 by rw [← sq, hε])]
        ring
      field_simp at this
      linear_combination this - r * hε
    obtain rfl : r' = ε * r := by
      rcases mul_eq_zero.1 hrr with e | e
      · exact sub_eq_zero.1 e
      · exfalso
        refine hroot (σ := σ' * σ * ε ^ n) (τ := -ε) ?_ (by rw [neg_sq, hε]) (i := 2 * n)
          (by omega) ?_
        · rw [mul_pow, mul_pow, hσ', hσ, hεn, one_mul, one_mul]
        · rw [hr', hr, mul_pow] at e
          linear_combination e
    rcases sq_eq_one_cases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp only [one_mul, mul_neg, inv_neg, neg_mul, neg_neg, and_self, true_or,
        or_true]
  · have hq' : q' = ε * q⁻¹ := by field_simp; linear_combination e
    subst hq'
    have hrr : (r' + ε * r) * (r' * r - ε) = 0 := by
      have : r' - r'⁻¹ = -(ε * (r - r⁻¹)) := by
        rw [← hl', ← hl, mul_inv, inv_inv,
          inv_eq_of_mul_eq_one_right (show ε * ε = 1 by rw [← sq, hε])]
        ring
      field_simp at this
      linear_combination this - r * hε
    have hrε : r' = ε * r⁻¹ := by
      rcases mul_eq_zero.1 hrr with e | e
      · exfalso
        refine hroot (σ := ε * σ) (τ := -(σ' * ε ^ n)) (by rw [mul_pow, hε, hσ, one_mul])
          (by rw [neg_sq, mul_pow, hσ', hεn, one_mul]) (i := 2 * n) (by omega) ?_
        rw [hr', hr, mul_pow, inv_pow] at e
        field_simp at e
        linear_combination e
      · field_simp
        linear_combination e
    subst hrε
    have h2 : (γ ^ 2 - 1) * (γ ^ 2 + 1) = 0 := by linear_combination h.gamma_pow
    rcases mul_eq_zero.1 h2 with g | g
    · have gi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by linear_combination g)
      rcases sq_eq_one_cases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        simp only [one_mul, mul_neg, inv_neg, neg_mul, neg_neg, mul_inv, inv_inv,
          gi, and_self, true_or, or_true]
    · have gi : γ⁻¹ = -γ := inv_eq_of_mul_eq_one_right (by linear_combination -g)
      rcases sq_eq_one_cases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        simp only [one_mul, mul_neg, inv_neg, neg_mul, neg_neg, mul_inv, inv_inv,
          gi, and_self, true_or, or_true]

end TubaWenzl
