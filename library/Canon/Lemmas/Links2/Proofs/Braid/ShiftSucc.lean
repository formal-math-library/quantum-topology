import Canon.Lemmas.NgDGA.Markov
import Canon.Published3.Braid.Shift

/-!
# Shifts of braids by one strand

The homomorphism `NgDGA.shiftSucc` that adds a straight first strand to a braid is the shift by one
strand.

## Main results

* `Published2.Links.Braid.shiftSucc_eq_shift`
-/

namespace Published2.Links.Braid

/-- **The shifts of braids by one strand agree.** For every number `n` of strands the homomorphism
`NgDGA.shiftSucc n` is the case of `Published3.Braid.shift` in which one straight strand is added on
the left and none on the right. -/
theorem shiftSucc_eq_shift (n : ℕ) :
    NgDGA.shiftSucc n = Published3.Braid.shift 1 (Nat.add_comm 1 n).le :=
  _root_.Braid.BraidGroup.hom_ext fun i => by
    rw [NgDGA.shiftSucc_σ, Published3.Braid.shift, _root_.Braid.BraidGroup.shiftHom_σ]
    congr 1
    exact Fin.ext (Nat.add_comm _ _)

end Published2.Links.Braid
