import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Published2.TemperleyLieb.WenzlSequence

/-!
# Wenzl's sequence

The Jones–Wenzl idempotents of the first strands, in one Temperley–Lieb algebra, are the same in the
proofs and officially.

## Main results

* `algEquiv_wenzlSeq`: the two sequences agree.
-/

namespace Published2.Links.TemperleyLieb

open Canon

universe u

/-- Wenzl's sequence in the Temperley–Lieb algebra of the proofs is the official one, for all
numbers of strands, all indices, all rings and all loop values. -/
theorem algEquiv_wenzlSeq {R : Type u} [CommRing R] (δ : R) (n : ℕ) : ∀ j : ℕ,
    algEquiv δ n (TL.wenzlSeq δ n j) = Published2.TemperleyLieb.wenzlSequence R δ n j
  | 0 => map_one _
  | 1 => map_one _
  | j + 2 => by
    rw [TL.wenzlSeq, Published2.TemperleyLieb.wenzlSequence, ← algEquiv_wenzlSeq δ n (j + 1),
      map_sub, map_smul, map_mul, map_mul, TL.eNat]
    by_cases h : j + 1 < n
    · rw [dif_pos h, dif_pos (by omega), algEquiv_e, Nat.cast_succ]
    · rw [dif_neg h, dif_neg (by omega), map_zero, mul_zero, zero_mul, smul_zero, sub_zero]

end Published2.Links.TemperleyLieb
