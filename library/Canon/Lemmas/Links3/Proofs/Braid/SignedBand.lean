import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.BandSchedule

/-!
# Squared bands with a sign

`Canon.BraidGroup.signedBand n s t pos` makes the strands in two positions `s < t` turn once round
each other, in one direction or the other; it is the pure braid `Braid.PureBraidGroup.A s t` or its
inverse.

## Main results

* `Published3.Links.SignedBand.groupEquiv_A`: the square of a band.
* `Published3.Links.SignedBand.signedBand_agreement`: the square with its sign.
-/

namespace Published3.Links.SignedBand

open Braid.PureBraidGroup

variable {n : ℕ}

/-- The isomorphism of the presentations sends the full twist of two strands to the square of the
band between their positions. -/
theorem groupEquiv_A {s t : Fin n} (h : s < t) :
    Bridge.Braid.groupEquiv n (A s t) = Canon.BraidGroup.natBand n s t ^ 2 := by
  obtain ⟨t, ht⟩ := t
  change (s : ℕ) + 1 ≤ t at h
  induction t, h using Nat.le_induction with
  | base =>
    rw [Canon.BraidGroup.natBand_succ_self,
      Canon.BraidGroup.natGen_of_lt (show (s : ℕ) < n - 1 by omega), ← Bridge.Braid.groupEquiv_σ,
      ← map_pow]
    exact congrArg _ (A_adjacent (⟨s, by omega⟩ : Fin (n - 1)))
  | succ t h ih =>
    show _ = Canon.BraidGroup.natBand n s (t + 1) ^ 2
    rw [Canon.BraidGroup.natBand_succ h, conj_pow, ← ih (by omega),
      Canon.BraidGroup.natGen_of_lt (show t < n - 1 by omega), ← Bridge.Braid.groupEquiv_σ,
      ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (A_succ_right (t := (⟨t, by omega⟩ : Fin n)) h ht)

/-- **Squared bands.** For two positions `s < t`, the isomorphism of the presentations sends the
pure braid `A s t`, or its inverse, to the squared band of the same sign. -/
theorem signedBand_agreement {s t : Fin n} (h : s < t) (pos : Bool) :
    Bridge.Braid.groupEquiv n (if pos then A s t else (A s t)⁻¹) =
      Canon.BraidGroup.signedBand n s t pos := by
  cases pos
  · exact (map_inv _ _).trans (congrArg _ (groupEquiv_A h))
  · exact groupEquiv_A h

end Published3.Links.SignedBand
