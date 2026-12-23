/-
The q-antisymmetriser is the only idempotent on which the generators act by `-1`.
-/
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Links2.HeckeA.WeightedSum
import Canon.Published3.Hecke.Antisymmetriser
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The idempotent of the sign representation

Where the quantum factorial does not vanish, the q-antisymmetriser is the only non-zero idempotent
of the Hecke algebra that each generator multiplies by `-1`.

## Main results

* `Published3.Hecke.qFactorial_inv_eq_sum`: the quantum factorial counts the permutations by their
  inversions.
* `Published3.Hecke.antisymmetriser_eq_sum`: the antisymmetriser as a sum over the permutations.
* `Published3.Hecke.antisymmetriser_mul_eq_signRep_smul`: the right multiplication of the
  antisymmetriser is the sign representation.
* `Published3.Hecke.antisymmetriser_mul_of_sign`: it fixes the elements on which the generators act
  by `-1`.
* `Published3.Hecke.eq_antisymmetriser`: uniqueness.
-/

namespace Published3.Hecke

open HeckeAlgebraB Garside.Perm Published2.HeckeA

/-- The sign representation sends the element of a permutation to its sign. -/
theorem signRep_standardBasis {R : Type*} [CommRing R] (q : R) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    signRep q n (standardBasis (q - 1) q n π) = (-1) ^ invCount π := by
  obtain ⟨w, hw⟩ := exists_isReducedWord π
  have h : (signRep q n : _ → R) ∘ T (q - 1) q = fun _ => -1 := funext fun i => lift_T _ _ _ _ _ _ i
  rw [standardBasis_apply _ _ hw, map_list_prod, List.map_map, h, List.map_const',
    List.prod_replicate, length_eq_invCount hw]

variable {k : Type*} [Field k] (q : kˣ) {n : ℕ}

/-- The quantum factorial counts the permutations by their inversions. -/
theorem qFactorial_inv_eq_sum :
    (qFactorial q⁻¹ n : k) = ∑ π : Equiv.Perm (Fin n), (q : k)⁻¹ ^ invCount π := by
  rw [sum_pow_invCount, qFactorial]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [qInt, show ((j : ℤ) + 1).toNat = j + 1 by omega, show (-((j : ℤ) + 1)).toNat = 0 by omega,
    Finset.sum_range_zero, sub_zero]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The weights of the antisymmetriser are those of an eigenvector. -/
theorem mul_neg_inv_sq : (q : k) * (-(q : k)⁻¹) ^ 2 = (q : k)⁻¹ := by
  rw [neg_sq, sq, mul_inv_cancel_left₀ q.ne_zero]

/-- The antisymmetriser with powers of `-q⁻¹` as coefficients. -/
theorem antisymmetriser_eq_sum : antisymmetriser q n = (qFactorial q⁻¹ n)⁻¹ •
    ∑ π, (-(q : k)⁻¹) ^ invCount π • standardBasis ((q : k) - 1) (q : k) n π := by
  rw [antisymmetriser, Published2.heckeSymmetrizer, Ring.inverse_eq_inv', mul_neg_inv_sq,
    qFactorial_inv_eq_sum]

/-- Where the quantum factorial vanishes, the antisymmetriser is `0`. -/
theorem antisymmetriser_eq_zero (h : (qFactorial q⁻¹ n : k) = 0) : antisymmetriser q n = 0 := by
  rw [antisymmetriser_eq_sum, h, inv_zero, zero_smul]

/-- The generators multiply the antisymmetriser by `-1`, from both sides. -/
theorem antisymmetriser_sign (i : Fin (n - 1)) :
    T _ _ i * antisymmetriser q n = -antisymmetriser q n ∧
      antisymmetriser q n * T _ _ i = -antisymmetriser q n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hq : (q : k) * -(q : k)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ q.ne_zero]
    have hc : (q : k) * (-(q : k)⁻¹) ^ 2 = ((q : k) - 1) * -(q : k)⁻¹ + 1 := by
      linear_combination (-(q : k)⁻¹ - 1) * hq
    have h1 := T_mul_weightedSum (m := m) hc i
    have h2 := weightedSum_mul_T (m := m) hc i
    rw [hq, neg_one_smul] at h1 h2
    rw [antisymmetriser_eq_sum, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    exact ⟨congrArg (_ • ·) h1, congrArg (_ • ·) h2⟩

/-- The right multiplication of the antisymmetriser is the sign representation. -/
theorem antisymmetriser_mul_eq_signRep_smul (x : HeckeAlgebraB k ((q : k) - 1) (q : k) n) :
    antisymmetriser q n * x = signRep (q : k) n x • antisymmetriser q n := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]; rfl
  | gen i => rw [(antisymmetriser_sign q i).2, signRep, lift_T, neg_one_smul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | mul x y hx hy => rw [← mul_assoc, hx, smul_mul_assoc, hy, smul_smul, map_mul]

variable {q}

/-- The sign representation is `1` on the antisymmetriser. -/
theorem signRep_antisymmetriser (hn : (qFactorial q⁻¹ n : k) ≠ 0) :
    signRep (q : k) n (antisymmetriser q n) = 1 := by
  rw [antisymmetriser_eq_sum, map_smul, map_sum]
  simp only [map_smul, signRep_standardBasis, smul_eq_mul, ← mul_pow, neg_mul_neg, mul_one]
  rw [← qFactorial_inv_eq_sum, inv_mul_cancel₀ hn]

/-- The antisymmetriser fixes the elements that each generator multiplies by `-1`. -/
theorem antisymmetriser_mul_of_sign (hn : (qFactorial q⁻¹ n : k) ≠ 0)
    {x : HeckeAlgebraB k ((q : k) - 1) (q : k) n} (hx : ∀ i, T _ _ i * x = -x) :
    antisymmetriser q n * x = x := by
  have h (y : HeckeAlgebraB k ((q : k) - 1) (q : k) n) : y * x = signRep (q : k) n y • x := by
    induction y using HeckeAlgebraB.induction_on with
    | scalar r => rw [AlgHom.commutes, ← Algebra.smul_def]; rfl
    | gen i => rw [hx, signRep, lift_T, neg_one_smul]
    | add y z hy hz => rw [add_mul, hy, hz, map_add, add_smul]
    | mul y z hy hz => rw [mul_assoc, hz, mul_smul_comm, hy, smul_smul, map_mul, mul_comm]
  rw [h, signRep_antisymmetriser hn, one_smul]

/-- **Uniqueness.**  A non-zero idempotent that each generator multiplies by `-1` from the left is
the antisymmetriser. -/
theorem eq_antisymmetriser (hn : (qFactorial q⁻¹ n : k) ≠ 0)
    {e : HeckeAlgebraB k ((q : k) - 1) (q : k) n} (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h : ∀ i, T _ _ i * e = -e) : e = antisymmetriser q n := by
  have h1 : e = signRep (q : k) n e • antisymmetriser q n :=
    (antisymmetriser_mul_of_sign hn h).symm.trans (antisymmetriser_mul_eq_signRep_smul q e)
  have h2 : IsIdempotentElem (signRep (q : k) n e) := he.map _
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2 with h3 | h3
  · exact absurd (h1.trans (by rw [h3, zero_smul])) h0
  · rwa [h3, one_smul] at h1

end Published3.Hecke
