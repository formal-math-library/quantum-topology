/-
Sequences of Jones projections with a Markov trace: two definitions agree.
-/
import Canon.Lemmas.Subfactor.MarkovSequence
import Canon.Published.Subfactor.JonesSequence

/-!
# Sequences of Jones projections with a Markov trace

`Subfactor.MarkovSequence.IsMarkovSequence` is the notion for complex algebras and a real parameter
`τ`, and `Published.Subfactor.IsMarkovSequence` for algebras over any commutative ring, with a
parameter in the ring.  The first is the second over the complex numbers, for the real parameters.

## Main results

* `Published.Links.MarkovSequence.isMarkovSequence_iff`: the two notions agree.
-/

namespace Published.Links.MarkovSequence

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `Subfactor.MarkovSequence.IsMarkovSequence` agrees with `Published.Subfactor.IsMarkovSequence`:
for every sequence of elements of a complex algebra, every linear functional and every real
parameter `τ`, one holds exactly when the other does. -/
theorem isMarkovSequence_iff (e : ℕ → A) (tr : A →ₗ[ℂ] ℂ) (τ : ℝ) :
    _root_.Subfactor.MarkovSequence.IsMarkovSequence e tr τ ↔
      Published.Subfactor.IsMarkovSequence (τ : ℂ) e tr :=
  ⟨fun h => ⟨⟨h.idem, h.mul_succ_mul, h.succ_mul_mul, h.comm⟩, h.tr_one, h.tr_comm, h.markov⟩,
    fun h => ⟨⟨h.isIdempotentElem, h.mul_succ_mul, h.succ_mul_mul, h.commute⟩, h.map_mul_comm,
      h.map_one, h.markov⟩⟩

end Published.Links.MarkovSequence
