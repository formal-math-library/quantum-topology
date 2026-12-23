import Canon.Other.Proofs.Lemmas.Subfactor.MarkovUniqueness
import Canon.Published.Subfactor.JonesSequence

/-!
# Sequences of Jones projections

The uniqueness of the Markov trace is proved for sequences of idempotents with
`Canon.MarkovUniqueness.IsJonesFamily`.  These are the official sequences of Jones projections with
a parameter that is not zero.
-/

namespace Published2.Links.Subfactor

open Canon.MarkovUniqueness Published.Subfactor

/-- For all elements `e 0`, `e 1`, … of a complex algebra the relations that the proofs use are the
official ones, together with `τ ≠ 0`. -/
theorem isJonesFamily_iff {R : Type*} [Ring R] [Algebra ℂ R] {e : ℕ → R} {τ : ℂ} :
    IsJonesFamily e τ ↔ IsJonesSequence τ e ∧ τ ≠ 0 :=
  ⟨fun h => ⟨⟨h.sq_eq, h.mul_succ_mul, h.succ_mul_mul, h.comm⟩, h.ne_zero⟩,
    fun ⟨h, h0⟩ => ⟨h.isIdempotentElem, h.commute, h.succ_mul_mul, h.mul_succ_mul, h0⟩⟩

end Published2.Links.Subfactor
