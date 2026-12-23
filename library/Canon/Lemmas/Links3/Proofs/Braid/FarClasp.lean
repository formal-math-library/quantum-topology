import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.Braid.FarClasp

/-!
# The clasp of the first strand with a later one

`Canon.BraidGroup.farClasp n k` makes the strands in the positions `0` and `k` turn once round each
other; it is the pure braid `Braid.PureBraidGroup.A 0 k`.

## Main results

* `Published3.Links.FarClasp.groupEquiv_A`
-/

namespace Published3.Links.FarClasp

/-- **Far clasps.** The isomorphism of the presentations sends the full twist of the first strand
and a later one to the far clasp of their positions. -/
theorem groupEquiv_A {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    Bridge.Braid.groupEquiv n (Braid.PureBraidGroup.A ⟨0, by omega⟩ ⟨k, hn⟩) =
      Canon.BraidGroup.farClasp n k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show Canon.BraidGroup.farClasp n 1 = Canon.BraidGroup.σ ⟨0, by omega⟩ ^ 2 by
      simp [Canon.BraidGroup.farClasp, Canon.BraidGroup.turn,
        Canon.BraidGroup.natGen_of_lt (show 0 < n - 1 by omega), pow_two],
      ← Bridge.Braid.groupEquiv_σ, ← map_pow]
    exact congrArg _ (Braid.PureBraidGroup.A_adjacent (⟨0, by omega⟩ : Fin (n - 1)))
  | succ k hk ih =>
    have h := Braid.PureBraidGroup.A_succ_right (s := ⟨0, by omega⟩) (t := (⟨k, by omega⟩ : Fin n))
      (by simp [Fin.lt_def]; omega) hn
    rw [← Canon.BraidGroup.conj_farClasp hk hn, ← ih (by omega),
      Canon.BraidGroup.natGen_of_lt (show k < n - 1 by omega), ← Bridge.Braid.groupEquiv_σ,
      ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ h

end Published3.Links.FarClasp
