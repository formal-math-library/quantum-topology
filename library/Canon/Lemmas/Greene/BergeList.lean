import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

/-!
# The arithmetic Berge list

The pairs `(p, k)` of an order of the first homology of a lens space and a class `k` in it that
the Berge knots with a positive surgery to the 3-sphere realise, sorted by type.  A positive
divisor and its cofactor are written `d` and `e`.

## Main definitions

* `Greene.IsBergeI`, …, `Greene.IsBergeX`: the types (type VI lies inside type V, types XI and
  XII are types IX and X with negative `k`).
* `Greene.IsBergeParameter p k`: one of the types holds.
-/

namespace Greene

/-- Type I: `p = i k ± 1` with `i` and `k` coprime. -/
def IsBergeI (p k : ℤ) : Prop :=
  ∃ i : ℤ, 0 < i ∧ 0 < k ∧ IsCoprime i k ∧ (p = i * k + 1 ∨ p = i * k - 1)

/-- Type II: `p = i k ± 1` with `i, k ≥ 4` of greatest common divisor two. -/
def IsBergeII (p k : ℤ) : Prop :=
  ∃ i : ℤ, 4 ≤ i ∧ 4 ≤ k ∧ Int.gcd i k = 2 ∧ (p = i * k + 1 ∨ p = i * k - 1)

/-- Type III: `k + 1 = d e` or `k - 1 = d e` with `e` odd, and the matching congruence. -/
def IsBergeIII (p k : ℤ) : Prop :=
  ∃ d e : ℤ, 0 < k ∧ 0 < d ∧ Odd e ∧
    ((k + 1 = d * e ∧ (k ^ 2 ∣ p - (2 * k - 1) * d ∨ k ^ 2 ∣ p + (2 * k - 1) * d)) ∨
      (k - 1 = d * e ∧ (k ^ 2 ∣ p - (2 * k + 1) * d ∨ k ^ 2 ∣ p + (2 * k + 1) * d)))

/-- Type IV: `2 k + 1 = d e` or `2 k - 1 = d e`, and the matching congruence. -/
def IsBergeIV (p k : ℤ) : Prop :=
  ∃ d e : ℤ, 0 < k ∧ 0 < d ∧
    ((2 * k + 1 = d * e ∧ (k ^ 2 ∣ p - (k - 1) * d ∨ k ^ 2 ∣ p + (k - 1) * d)) ∨
      (2 * k - 1 = d * e ∧ (k ^ 2 ∣ p - (k + 1) * d ∨ k ^ 2 ∣ p + (k + 1) * d)))

/-- Type V: `k + 1 = d e` or `k - 1 = d e` with `d` odd, and the matching congruence. -/
def IsBergeV (p k : ℤ) : Prop :=
  ∃ d e : ℤ, 0 < k ∧ 0 < d ∧ Odd d ∧
    ((k + 1 = d * e ∧ (k ^ 2 ∣ p - (k + 1) * d ∨ k ^ 2 ∣ p + (k + 1) * d)) ∨
      (k - 1 = d * e ∧ (k ^ 2 ∣ p - (k - 1) * d ∨ k ^ 2 ∣ p + (k - 1) * d)))

/-- Type VII: `p` divides `k² + k + 1`. -/
def IsBergeVII (p k : ℤ) : Prop :=
  p ∣ k ^ 2 + k + 1

/-- Type VIII: `p` divides `k² - k - 1`. -/
def IsBergeVIII (p k : ℤ) : Prop :=
  p ∣ k ^ 2 - k - 1

/-- Type IX: `11 p = 2 k² + k + 1` and `k ≡ 2` modulo `11`; a negative `k` gives type XI. -/
def IsBergeIX (p k : ℤ) : Prop :=
  11 * p = 2 * k ^ 2 + k + 1 ∧ (11 : ℤ) ∣ k - 2

/-- Type X: `11 p = 2 k² + k + 1` and `k ≡ 3` modulo `11`; a negative `k` gives type XII. -/
def IsBergeX (p k : ℤ) : Prop :=
  11 * p = 2 * k ^ 2 + k + 1 ∧ (11 : ℤ) ∣ k - 3

/-- The pair `(p, k)` is on the Berge list. -/
def IsBergeParameter (p k : ℤ) : Prop :=
  IsBergeI p k ∨ IsBergeII p k ∨ IsBergeIII p k ∨ IsBergeIV p k ∨ IsBergeV p k ∨
    IsBergeVII p k ∨ IsBergeVIII p k ∨ IsBergeIX p k ∨ IsBergeX p k

/-- Type I pairs are on the list. -/
theorem IsBergeI.isBergeParameter {p k : ℤ} (h : IsBergeI p k) : IsBergeParameter p k :=
  Or.inl h

/-- Type II pairs are on the list. -/
theorem IsBergeII.isBergeParameter {p k : ℤ} (h : IsBergeII p k) : IsBergeParameter p k :=
  Or.inr (Or.inl h)

/-- Type III pairs are on the list. -/
theorem IsBergeIII.isBergeParameter {p k : ℤ} (h : IsBergeIII p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inl h))

/-- Type IV pairs are on the list. -/
theorem IsBergeIV.isBergeParameter {p k : ℤ} (h : IsBergeIV p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Type V pairs are on the list. -/
theorem IsBergeV.isBergeParameter {p k : ℤ} (h : IsBergeV p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Type VII pairs are on the list. -/
theorem IsBergeVII.isBergeParameter {p k : ℤ} (h : IsBergeVII p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- Type VIII pairs are on the list. -/
theorem IsBergeVIII.isBergeParameter {p k : ℤ} (h : IsBergeVIII p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Type IX pairs are on the list. -/
theorem IsBergeIX.isBergeParameter {p k : ℤ} (h : IsBergeIX p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- Type X pairs are on the list. -/
theorem IsBergeX.isBergeParameter {p k : ℤ} (h : IsBergeX p k) : IsBergeParameter p k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

end Greene
