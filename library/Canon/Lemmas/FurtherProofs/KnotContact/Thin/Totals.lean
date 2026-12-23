/-
The discs over a whole block of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data
import Mathlib.Algebra.DualNumber

/-!
# Totals of blocks

The integers of a single step depend on the choice of the long chords inside its block.  The totals
of the steps of a block do not, and they are determined by those half turns that have one letter.

## Main definitions

* `KnotContact.Thin.StepCounts.IsUnital D N`: what is known of the integers from the lists of words.
* `KnotContact.Thin.StepCounts.finishTotal`, `KnotContact.Thin.StepCounts.startTotal`: the totals.
* `KnotContact.Thin.Blocks.crossingSum`: the sum over the crossings of two strands.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n : ℕ}

namespace StepCounts

/-- What is known of the integers from the lists of words.  A short chord bounds its neighbours and
products of shorter ones; those between the two strands of a letter bound their neighbours alone.
The four numbers of half turns without corners agree. -/
structure IsUnital (D : StepCounts n) (N : ℤ) : Prop where
  short : ∀ k g, ∃ rank : OffDiag (Fin n) → ℕ, ∀ p, ∃ x y : ℤˣ,
    D.short k g p - ((x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true)) ∈
      Submodule.span ℤ {z | ∃ w : List (OffDiag (Fin n) × Bool),
        2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < rank p) ∧ z = (w.map (FreeAlgebra.ι ℤ)).prod}
  letter : ∀ k g p, p = outward g ∨ p = inward g → ∃ x y : ℤˣ, D.short k g p =
    (x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true)
  turn_α : ∀ b i j, j < i → (D.turn b).α i j = 0
  turn_β : ∀ b i j, i < j → (D.turn b).β i j = 0
  turn_δ : ∀ b, (D.turn b).δ = N
  turn_γ : ∀ b, (D.turn b).γ = N

/-- The number of strips from the short chord `p` in the step `k` through the letter `g` to its
neighbour before the step, with `false`, or after it, with `true`. -/
def strip (D : StepCounts n) (k : ℕ) (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n)) (u : Bool) :
    ℤ :=
  (FreeAlgebra.lift ℤ (Pi.single (p, u) (DualNumber.eps : DualNumber ℤ)) (D.short k g p)).snd

/-- The short chord `p` after some steps of the block `j` with the letter `g`, as a multiple of that
at its beginning, up to products and boundaries. -/
def multiple (D : StepCounts n) (q j : ℕ) (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n)) : ℕ → ℤ
  | 0 => 1
  | k + 1 => -(D.strip (j * q + k) g p false * D.strip (j * q + k) g p true * multiple D q j g p k)

/-- The number of discs over the block `j` from a long chord that ends on the outer strand of the
letter `g` to one that ends on the inner strand, where both begin on the resting strand `i`. -/
def finishTotal (D : StepCounts n) (q j : ℕ) (g : Fin (n - 1) × Bool) (i : Fin n) : ℤ :=
  ∑ k ∈ Finset.range q, ∑ u : Bool, ∑ v,
    D.multiple q j g (outward g) (k + u.toNat) * D.finish (j * q + k) g i u v

/-- The number of discs over the block `j` from a long chord that begins on the outer strand of the
letter `g` to one that begins on the inner strand, where both end on the resting strand `i`. -/
def startTotal (D : StepCounts n) (q j : ℕ) (g : Fin (n - 1) × Bool) (i : Fin n) : ℤ :=
  ∑ k ∈ Finset.range q, ∑ u, ∑ v : Bool,
    D.multiple q j g (inward g) (k + v.toNat) * D.start (j * q + k) g i u v

end StepCounts

namespace Blocks

/-- The factor of the cord `p` after the first `j` blocks, if the block `k` with the letter `g` has
the factors `x k g`. -/
def factor (β : Blocks n) (x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ) (p : OffDiag (Fin n))
    (j : ℕ) : ℤ :=
  ∏ k ∈ Finset.range j, (β.getD k none).elim 1 fun g => x k g (pairMap (β.slot k) p)

/-- The sum over the crossings of the strands of the cord `p`: of `F`, at the slot where the second
strand begins, if the first one is the outer one, and of `S`, at the slot where the first strand
ends, if the second one is. -/
def crossingSum (β : Blocks n) (x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ)
    (F S : ℕ → Fin (n - 1) × Bool → Fin n → ℤ) (p : OffDiag (Fin n)) : ℤ :=
  ∑ k ∈ Finset.range β.length, (β.getD k none).elim 0 fun g => β.factor x p k *
    ((if pairMap (β.slot k) p = outward g then F k g p.1.2 else 0) +
      if pairMap (β.slot k) p = inward g then S k g (β.slot β.length p.1.1) else 0)

end Blocks

end KnotContact.Thin

end
