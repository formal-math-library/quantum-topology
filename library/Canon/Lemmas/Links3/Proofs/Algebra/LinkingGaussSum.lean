/-
The Gauss sum of a pairing by representatives in the unit interval.
-/
import Canon.Lemmas.Links3.Algebra.CyclicPairing
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin
import Canon.Published3.Algebra.LinkingGaussSum

/-!
# Two Gauss sums of a linking pairing

For a pairing of a finite abelian group with values in `ℚ/ℤ` and an integer `n`, the sum of the
exponentials of `n` times the representatives in `[0, 1)` is the Gauss sum of the quadratic function
of `n` times the pairing. For a sign it is the Gauss sum of the pairing for this sign.

## Main results

* `Published3.Links.LinkingGaussSum.linkingGaussSum_eq_smul`: the two sums for every integer.
* `Published3.Links.LinkingGaussSum.linkingGaussSum_eq`: the two sums for a sign.
-/

namespace Published3.Links.LinkingGaussSum

variable {G : Type*} [AddCommGroup G] [Finite G] (b : G →+ G →+ AddCircle (1 : ℚ))

/-- On a finite abelian group, the sum of the numbers `exp (2πi n b(y, y))`, computed on the
representatives in `[0, 1)`, is the Gauss sum of the pairing `n b` for the sign `1`. -/
theorem linkingGaussSum_eq_smul (n : ℤ) :
    Canon.linkingGaussSum n b = Published3.linkingGaussSum (n • b) 1 := by
  have := Fintype.ofFinite G
  rw [Canon.linkingGaussSum, finsum_eq_sum_of_fintype, Published3.linkingGaussSum,
    CyclicPairing.gaussBrown_eq_sum _
      (fun y => n * (AddCircle.equivIco (1 : ℚ) 0 (b y y) : ℚ)) fun y => ?_]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Canon.rationalCircleExp]
    push_cast
    congr 1
    ring
  · change ((1 : ℤˣ) : ℤ) • n • b y y = _
    rw [Units.val_one, one_smul, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_equivIco]

/-- On a finite abelian group, the sum of the numbers `exp (2πi ε b(y, y))`, computed on the
representatives in `[0, 1)`, is the Gauss sum of the pairing `b` for the sign `ε`. -/
theorem linkingGaussSum_eq (ε : ℤˣ) :
    Canon.linkingGaussSum (ε : ℤ) b = Published3.linkingGaussSum b ε := by
  rw [linkingGaussSum_eq_smul, Published3.linkingGaussSum, Published3.linkingGaussSum]
  congr 2
  exact funext fun y => one_smul ℤ _

end Published3.Links.LinkingGaussSum
