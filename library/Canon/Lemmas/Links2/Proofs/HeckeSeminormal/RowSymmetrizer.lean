/-
The idempotent of a row in the proofs and the official symmetrizer.
-/
import Canon.Lemmas.Links2.HeckeA.WeightedSum
import Canon.Lemmas.SkeinStructure.SolidTorus.RowValue
import Canon.Published2.HeckeSymmetrizer

/-!
# The idempotent of a row in the Hecke algebra

The proofs take the idempotent of a row of `n` cells from the seminormal representations, as the
matrix unit of the only standard tableau of this shape. Officially it is the sum of the permutation
basis, divided by the quantum factorial.

## Main result

* `Published2.Links.HeckeSeminormal.rowIdempotent_eq`: the two elements are equal.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep SkeinStructure

namespace Published2.Links.HeckeSeminormal

variable {K : Type*} [Field K] [CharZero K] {t : Kˣ}

/-- **The matrix unit of the row of `n` cells is the symmetrizer**, the sum of the permutation
basis divided by `∑ t ^ ℓ(π)`, for every admissible parameter `t`. -/
theorem rowIdempotent_eq (ht : Admissible t) (n : ℕ) :
    rowIdempotent ht n = heckeSymmetrizer ((t : K) - 1) (t : K) 1 n := by
  set w := ∑ π : Equiv.Perm (Fin n), (1 : K) ^ Garside.Perm.invCount π •
    HeckeA.standardBasis ((t : K) - 1) (t : K) n π with hw
  set N := ∑ π : Equiv.Perm (Fin n), ((t : K) * 1 ^ 2) ^ Garside.Perm.invCount π
  have h0 : w ≠ 0 := fun h => by
    have := HeckeA.standardTrace_weightedSum ((t : K) - 1) (t : K) 1 n
    rw [← hw, h, map_zero] at this
    exact zero_ne_one this
  have hc : (t : K) * 1 ^ 2 = ((t : K) - 1) * 1 + 1 := by ring
  have hT (i : Fin (n - 1)) : T ((t : K) - 1) (t : K) i * w = (t : K) • w := by
    obtain _ | m := n
    · exact i.elim0
    · exact (HeckeA.T_mul_weightedSum (m := m) hc i).trans (by rw [mul_one])
  have h1 := mul_eq_character_smul (t : K) root_eq hT
  have h2 : N = character _ _ (t : K) root_eq n w :=
    smul_left_injective K h0 ((HeckeA.weightedSum_mul_self hc).symm.trans (h1 w))
  have h3 : w = N • rowIdempotent ht n := by
    rw [h2, ← rowIdempotent_mul, h1, character_rowIdempotent, one_smul]
  have hN : N ≠ 0 := fun h => h0 (by rw [h3, h, zero_smul])
  rw [heckeSymmetrizer, Ring.inverse_eq_inv', ← hw, h3, smul_smul, inv_mul_cancel₀ hN, one_smul]

end Published2.Links.HeckeSeminormal
