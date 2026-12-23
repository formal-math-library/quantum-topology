import Canon.Lemmas.Subfactor.MarkovSequence
import Canon.Published.Subfactor.JonesSequence

/-!
# Braid generators from Jones projections

The braid generator of an idempotent `p` is `(1 + q) p - 1`. `Published.Subfactor.braidGenerator`
takes one element of an algebra over a commutative ring, `Subfactor.MarkovSequence.braid` a sequence
of elements of a complex algebra and a number `i`.

## Main results

* `Published.Links.BraidGenerator.braid_eq`: the generator with number `i` is the generator of the
  term `e i`.
* `Published.Links.BraidGenerator.braidGenerator_eq`: every generator in a complex algebra is
  obtained from a constant sequence.
-/

namespace Published.Links.BraidGenerator

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The element `Subfactor.MarkovSequence.braid e q i` of a sequence `e` is the element
`Published.Subfactor.braidGenerator q (e i)` of its term with number `i`. -/
theorem braid_eq (e : ℕ → A) (q : ℂ) (i : ℕ) :
    _root_.Subfactor.MarkovSequence.braid e q i = Subfactor.braidGenerator q (e i) :=
  rfl

/-- In a complex algebra the element `Published.Subfactor.braidGenerator q p` is the value of
`Subfactor.MarkovSequence.braid` at the constant sequence `p`. -/
theorem braidGenerator_eq (q : ℂ) (p : A) (i : ℕ) :
    Subfactor.braidGenerator q p = _root_.Subfactor.MarkovSequence.braid (fun _ => p) q i :=
  rfl

end Published.Links.BraidGenerator
