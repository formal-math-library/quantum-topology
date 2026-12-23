/-
Two translations of overlapping intervals generate the translation by their greatest common divisor.
-/
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.GCD
import Mathlib.Order.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Published3.OrbitCounting

variable {R : ℤ → ℤ → Prop} {a b t a₁ b₁ t₁ a₂ b₂ t₂ : ℤ}

/-- A translation can be repeated inside an interval. -/
theorem translate_mul (hR : Equivalence R) (ht : 0 < t)
    (h : ∀ x, a ≤ x → x + t < b → R x (x + t)) (k : ℕ) {x : ℤ} (hx : a ≤ x)
    (hk : x + k * t < b) : R x (x + k * t) := by
  induction k with
  | zero => simpa using hR.refl x
  | succ k ih =>
    push_cast at hk ⊢
    have hkt : 0 ≤ k * t := mul_nonneg (Int.natCast_nonneg k) ht.le
    have e : x + (k + 1) * t = x + k * t + t := by ring
    rw [e] at hk ⊢
    exact hR.trans (ih (by omega)) (h _ (by omega) hk)

/-- A number of an interval can be moved by a translation to the first numbers after `j`. -/
theorem exists_translate (hR : Equivalence R) (ht : 0 < t)
    (h : ∀ x, a ≤ x → x + t < b → R x (x + t)) {j : ℤ} (ha : a ≤ j) {d : ℤ}
    (hd : 0 ≤ d) (hdt : j + t + d ≤ b) {x : ℤ} (hx : a ≤ x) (hxb : x + d < b) :
    ∃ y, j ≤ y ∧ y < j + t ∧ R x y ∧ R (x + d) (y + d) := by
  have hm := Int.emod_nonneg (x - j) ht.ne'
  have hm' := Int.emod_lt_of_pos (x - j) ht
  have hq := Int.emod_add_mul_ediv (x - j) t
  generalize (x - j) / t = q at hq
  refine ⟨j + (x - j) % t, by omega, by omega, ?_⟩
  have hy : j + (x - j) % t = x - t * q := by omega
  rw [hy]
  have hy1 : a ≤ x - t * q := by omega
  have hy2 : x - t * q + d < b := by omega
  rcases le_total 0 q with h0 | h0
  · lift q to ℕ using h0
    have e (z : ℤ) : z = z - t * q + q * t := by ring
    have e' : x + d = x - t * q + d + q * t := by ring
    constructor
    · have := translate_mul hR ht h q hy1 (by rw [← e]; omega)
      rw [← e] at this
      exact hR.symm this
    · have := translate_mul hR ht h q (x := x - t * q + d) (by omega) (by rw [← e']; omega)
      rw [← e'] at this
      exact hR.symm this
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    obtain rfl : q = -p := by omega
    have e : x - t * -p = x + p * t := by ring
    have e' : x - t * -p + d = x + d + p * t := by ring
    constructor
    · rw [e]
      exact translate_mul hR ht h p hx (by rw [← e]; omega)
    · rw [e']
      exact translate_mul hR ht h p (by omega) (by rw [← e']; omega)

/-- **The periodic merger.**  Let an equivalence relation be invariant under a translation by `t₁`
in an interval and under a translation by `t₂` in another one, such that the intervals have at least
`t₁ + t₂` numbers in common.  Then it is invariant under the translation by the greatest common
divisor of `t₁` and `t₂` in the union. -/
theorem translate_gcd (hR : Equivalence R) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h₁ : ∀ x, a₁ ≤ x → x + t₁ < b₁ → R x (x + t₁))
    (h₂ : ∀ x, a₂ ≤ x → x + t₂ < b₂ → R x (x + t₂))
    (ho : max a₁ a₂ + t₁ + t₂ ≤ min b₁ b₂) {x : ℤ} (hx : min a₁ a₂ ≤ x)
    (hxb : x + Int.gcd t₁ t₂ < max b₁ b₂) : R x (x + Int.gcd t₁ t₂) := by
  have hd1 : (Int.gcd t₁ t₂ : ℤ) ≤ t₁ := Int.le_of_dvd ht₁ (Int.gcd_dvd_left ..)
  have hd2 : (Int.gcd t₁ t₂ : ℤ) ≤ t₂ := Int.le_of_dvd ht₂ (Int.gcd_dvd_right ..)
  have hab := Int.gcd_eq_gcd_ab t₁ t₂
  set d : ℤ := ((Int.gcd t₁ t₂ : ℕ) : ℤ)
  set j := max a₁ a₂
  have hd0 : 0 ≤ d := Int.natCast_nonneg _
  -- the translation by `t₁` modulo `t₁ + t₂` in the common part
  have step (u : ℤ) : R (j + u % (t₁ + t₂)) (j + (u + t₁) % (t₁ + t₂)) := by
    have hv := Int.emod_nonneg u (show t₁ + t₂ ≠ 0 by omega)
    have hv' := Int.emod_lt_of_pos u (show 0 < t₁ + t₂ by omega)
    rw [Int.add_emod, Int.emod_eq_of_lt ht₁.le (show t₁ < t₁ + t₂ by omega)]
    set v := u % (t₁ + t₂)
    rcases lt_or_ge v t₂ with hvt | hvt
    · rw [Int.emod_eq_of_lt (by omega) (by omega), ← add_assoc]
      exact h₁ _ (by omega) (by omega)
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have := h₂ (j + (v + t₁ - (t₁ + t₂))) (by omega) (by omega)
      rw [show j + (v + t₁ - (t₁ + t₂)) + t₂ = j + v by ring] at this
      exact hR.symm this
  have steps (k : ℤ) (u : ℤ) : R (j + u % (t₁ + t₂)) (j + (u + k * t₁) % (t₁ + t₂)) := by
    induction k using Int.induction_on generalizing u with
    | zero => simpa using hR.refl _
    | succ k ih =>
      have := step (u + k * t₁)
      rw [show u + k * t₁ + t₁ = u + (k + 1) * t₁ by ring] at this
      exact hR.trans (ih u) this
    | pred k ih =>
      have := step (u + (-k - 1) * t₁)
      rw [show u + (-k - 1) * t₁ + t₁ = u + -k * t₁ by ring] at this
      exact hR.trans (ih u) (hR.symm this)
  have common (z : ℤ) (hz : j ≤ z) (hz' : z + d < j + (t₁ + t₂)) : R z (z + d) := by
    have := steps (Int.gcdA t₁ t₂ - Int.gcdB t₁ t₂) (z - j)
    rw [Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel,
      show z - j + (Int.gcdA t₁ t₂ - Int.gcdB t₁ t₂) * t₁ =
        z - j + d + (t₁ + t₂) * -Int.gcdB t₁ t₂ by linear_combination -hab,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at this
    rwa [show j + (z - j + d) = z + d by ring] at this
  by_cases hA : a₁ ≤ x ∧ x + d < b₁
  · obtain ⟨y, hy, hy', hxy, hxy'⟩ := exists_translate hR ht₁ h₁ (j := j) (by omega) hd0 (by omega)
      hA.1 hA.2
    exact hR.trans hxy (hR.trans (common y hy (by omega)) (hR.symm hxy'))
  · have hB : a₂ ≤ x ∧ x + d < b₂ := by omega
    obtain ⟨y, hy, hy', hxy, hxy'⟩ := exists_translate hR ht₂ h₂ (j := j) (by omega) hd0 (by omega)
      hB.1 hB.2
    exact hR.trans hxy (hR.trans (common y hy (by omega)) (hR.symm hxy'))

end Published3.OrbitCounting
