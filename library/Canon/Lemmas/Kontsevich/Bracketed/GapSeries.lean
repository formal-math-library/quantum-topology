import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Topology.Knot.Kontsevich.Word

/-!
# The series of the gaps of a bracketed word

Let `φ` be a Drinfeld associator and let `a 0, a 1, …` be elements of an algebra, the letters.  The
series of the gap `i` of a bracketed word is the value of a strand `*`, on the left of the word,
that passes in front of the first `i` strands and back behind them, where the chord between `*` and
the strand number `p` is the letter `a p`.  Only the letters occur in it, because the chord between
two neighbouring words `u` and `v` differs from `-S u - S v`, with the sums `S` of the letters, by
an element that commutes with both.

## Main definitions

* `Kontsevich.Bracketed.gap`: the series of the gaps.
-/

open Associator PowerSeries

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]

/-- The sum of the `n` letters from the place `s` on. -/
def letterSum (a : ℕ → A) (s n : ℕ) : A := ∑ p ∈ Finset.range n, a (s + p)

/-- The series of the gap `i` of a bracketed word whose first letter is at the place `s`. -/
def treeGap (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a : ℕ → A) :
    FreeMagma Unit → ℕ → ℕ → PowerSeries A
  | .of _, s, i => if i = 0 then 1 else expSeries (1 : k) (a s)
  | .mul u v, s, i =>
    let x := letterSum a s u.length
    let y := letterSum a (s + u.length) v.length
    if i ≤ u.length then eval φ x (-x - y) * treeGap φ a u s i * eval φ (-x - y) x
    else eval φ x (-x - y) * PowerSeries.halfExp k x * eval φ y x *
      treeGap φ a v (s + u.length) (i - u.length) *
        eval φ x y * PowerSeries.halfExp k x * eval φ (-x - y) x

/-- The series of the gap `i` of a bracketed word, possibly empty. -/
def gap (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a : ℕ → A)
    (w : NonAssocWord Unit) (i : ℕ) : PowerSeries A :=
  WithOne.recOneCoe 1 (fun t => treeGap φ a t 0 i) w

end Kontsevich.Bracketed
