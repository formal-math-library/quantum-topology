/-
The moments of the trefoil are its symmetrically coloured HOMFLY-PT invariants.
-/
import Canon.Models.StatementNotions.TrefoilInvariants
import Canon.Published2.SymmetricHomfly.Trefoil
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The sequence of moments of the trefoil

The proofs write the unreduced invariants of the trefoil coloured by one row of boxes as moments,
for all values of the two variables in a field. The official invariants lie in the field `ℚ(a, q)`
and are finite sums of products of `q`-Pochhammer symbols.

## Main results

* `Published2.Links.Homfly.trefoilSeq_eq`: at the variables `a` and `q` the moments are the official
  invariants.
* `Published2.Links.Homfly.isSymmetricColouredHomfly_rightTrefoil_iff`: no other sequence gives the
  invariants of the right-handed trefoil in space.
-/

noncomputable section

namespace Published2.Links.Homfly

open _root_.Homfly _root_.Homfly.SymColour Finset
open scoped Manifold

section Gaussian

variable {R : Type*} [CommRing R] (x : Rˣ)

/-- A Gaussian binomial coefficient vanishes when the lower number is larger. -/
theorem qBinomialNat_of_lt : ∀ {m n : ℕ}, m < n → qBinomialNat x m n = 0
  | 0, _ + 1, _ => rfl
  | m + 1, n + 1, h => by
    rw [qBinomialNat, qBinomialNat_of_lt (by omega), qBinomialNat_of_lt (by omega), mul_zero,
      add_zero]

/-- A Gaussian binomial coefficient times the `q`-Pochhammer symbols of its denominator. -/
theorem qBinomialNat_mul_qPochhammer {m n : ℕ} (h : n ≤ m) :
    qBinomialNat x m n * (Ring.qPochhammer (x : R) x n * Ring.qPochhammer (x : R) x (m - n)) =
      Ring.qPochhammer (x : R) x m := by
  have hs (n : ℕ) : Ring.qPochhammer (x : R) x (n + 1) =
      Ring.qPochhammer (x : R) x n * (1 - x * x ^ n) := prod_range_succ _ _
  induction m generalizing n with
  | zero => simp [Nat.le_zero.1 h, qBinomialNat, Ring.qPochhammer]
  | succ m ih =>
    rcases n with - | n
    · simp [qBinomialNat, Ring.qPochhammer]
    have h1 := ih (Nat.le_of_succ_le_succ h)
    rw [qBinomialNat, Nat.add_sub_add_right, hs m, hs n]
    rcases (Nat.le_of_succ_le_succ h).lt_or_eq with h2 | rfl
    · have h3 := ih h2
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h2
      rw [show n + l + 1 - n = l + 1 by omega, hs] at h1 ⊢
      rw [show n + l + 1 - (n + 1) = l by omega, hs] at h3
      push_cast
      linear_combination (1 - (x : R) * x ^ n) * h1 + (x : R) ^ (n + 1) * (1 - x * x ^ l) * h3
    · rw [qBinomialNat_of_lt x n.lt_succ_self]
      linear_combination (1 - (x : R) * x ^ n) * h1

end Gaussian

/-- The sum of Gaussian binomial coefficients times `q`-Pochhammer symbols is the one that the
proofs define by its recursion. -/
theorem sum_qBinomialNat_mul_qPochhammer {K : Type*} [Field K] (x : Kˣ) (z : K) (r : ℕ) (w : K) :
    ∑ k ∈ range (r + 1), qBinomialNat x r k * w ^ k * Ring.qPochhammer z (x : K) k =
      StatementNotions.trefoilSum (-z) (x : K) r w := by
  induction r generalizing w with
  | zero => simp [qBinomialNat, StatementNotions.trefoilSum, Ring.qPochhammer]
  | succ r ih =>
    have h1 (k : ℕ) : qBinomialNat x (r + 1) (k + 1) * w ^ (k + 1) *
          Ring.qPochhammer z (x : K) (k + 1) =
        w * (qBinomialNat x r k * w ^ k * Ring.qPochhammer z (x : K) k) +
        -z * w * (qBinomialNat x r k * (w * x) ^ k * Ring.qPochhammer z (x : K) k) +
        qBinomialNat x r (k + 1) * (w * x) ^ (k + 1) * Ring.qPochhammer z (x : K) (k + 1) := by
      rw [qBinomialNat, show Ring.qPochhammer z (x : K) (k + 1) =
        Ring.qPochhammer z (x : K) k * (1 - z * x ^ k) from prod_range_succ _ _]
      push_cast
      ring
    have h2 : ∑ k ∈ range (r + 1), qBinomialNat x r (k + 1) * (w * x) ^ (k + 1) *
        Ring.qPochhammer z (x : K) (k + 1) + 1 =
          StatementNotions.trefoilSum (-z) (x : K) r (w * x) := by
      rw [← ih, sum_range_succ, qBinomialNat_of_lt x r.lt_succ_self, sum_range_succ' (n := r)]
      simp [qBinomialNat, Ring.qPochhammer]
    have h3 : qBinomialNat x (r + 1) 0 * w ^ 0 * Ring.qPochhammer z (x : K) 0 = 1 := by
      simp [qBinomialNat, Ring.qPochhammer]
    rw [StatementNotions.trefoilSum_succ' x.ne_zero, sum_range_succ', sum_congr rfl fun k _ => h1 k,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ih, ih, h3]
    linear_combination h2

/-- The official invariants are the reduced ones of the proofs times those of the unknot. -/
theorem trefoilValue_eq_trefoilReduced_mul : SymmetricHomfly.trefoilValue =
    fun r => StatementNotions.trefoilReduced r * symmetricUnknotValue r := by
  funext r
  have h0 (n : ℕ) : Ring.qPochhammer (((AQField.q : AQField) ^ 2)⁻¹)
      ((AQField.q : AQField) ^ 2)⁻¹ n ≠ 0 := prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun h =>
    StatementNotions.q_pow_ne_one (m := 2 * (j + 1)) (by omega) (by
      rw [pow_mul, ← inv_inj, ← inv_pow, inv_one, pow_succ', ← h])
  have h1 := sum_qBinomialNat_mul_qPochhammer (AQField.q ^ 2)⁻¹
    ((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2) r
    (((AQField.q : AQField) ^ 2)⁻¹ ^ (r + 1))
  push_cast at h1
  rw [SymmetricHomfly.trefoilValue, StatementNotions.trefoilReduced, ← h1, inv_div_inv, mul_comm]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  have h2 := qBinomialNat_mul_qPochhammer (AQField.q ^ 2)⁻¹ (Nat.lt_succ_iff.1 (mem_range.1 hk))
  push_cast at h2
  rw [← h2, mul_div_cancel_right₀ _ (mul_ne_zero (h0 _) (h0 _)), ← pow_mul, mul_comm k]

/-- **The moments of the trefoil.**  At the variables `a` and `q` of the field `ℚ(a, q)`, the
sequence of moments of the proofs is the official sequence of unreduced HOMFLY-PT invariants of the
right-handed trefoil coloured by the symmetric powers. -/
theorem trefoilSeq_eq :
    trefoilSeq AQField.a AQField.q = SymmetricHomfly.trefoilValue :=
  (eq_trefoilSeq (trefoilValue_eq_trefoilReduced_mul ▸
    StatementNotions.isReducedSymmetricColouredHomfly_rightTrefoil)).symm

/-- A function `P` gives the unreduced HOMFLY-PT invariants of the right-handed trefoil coloured by
the symmetric powers exactly when it is the sequence of moments of the proofs, at the variables `a`
and `q` of the field `ℚ(a, q)`. -/
theorem isSymmetricColouredHomfly_rightTrefoil_iff {P : ℕ → AQField} :
    IsSymmetricColouredHomfly Knot.rightTrefoil P ↔ P = trefoilSeq AQField.a AQField.q := by
  refine ⟨eq_trefoilSeq, ?_⟩
  rintro rfl
  obtain ⟨Q, hQ, -⟩ := existsUnique_isSymmetricColouredHomfly_rightTrefoil
  exact eq_trefoilSeq hQ ▸ hQ

end Published2.Links.Homfly
