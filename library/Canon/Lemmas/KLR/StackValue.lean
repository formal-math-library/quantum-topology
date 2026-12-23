/-
Values of stacks of pieces of Stendhal diagrams, after Webster, Knot invariants and higher
representation theory, §4.1.
-/
import Canon.KLR.WStendhalDiagram
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Algebra.Algebra.Defs

/-!
# Values of stacks of pieces

A Stendhal diagram is a stack of pieces, up to exchanging the heights of pieces on different
strands. To let the diagrams act on something, it is enough to say how the stacks act: a value of
stacks in an algebra turns stacking into products and does not see such an exchange.

## Main definitions

* `KLR.WStendhalDiagram.StackValue lam k A`: the values of stacks in the `k`-algebra `A`.
-/

universe u v w

namespace KLR.WStendhalDiagram

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- A stack over a stack is a stack. -/
theorem IsStack.append {D D' : List (Piece lam ν)} {a b c : StendhalTriple lam ν}
    (h : IsStack D b c) (h' : IsStack D' a b) : IsStack (D ++ D') a c := by
  induction D generalizing c with
  | nil => exact (show b = c from h) ▸ h'
  | cons p D ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

variable (lam) in
/-- A value in a `k`-algebra `A` of the stacks of pieces of Stendhal diagrams: an element of `A`
for each stack. These are the homomorphisms to `A` from the algebra of Stendhal diagrams up to
isotopy: `KLR.WStendhalDiagram.StackValue.exists_equiv_algHom_ofDiagram`. The value of a stack over
a stack is the product, and stacks that do not fit together multiply to `0`; so the stacks without
pieces, one for each arrangement of the strands, give orthogonal idempotents, and these have the sum
`1`. Exchanging the heights of two pieces on different strands keeps the value. -/
structure StackValue (k : Type v) [CommRing k] (A : Type w) [Semiring A] [Algebra k A] where
  /-- The value of a stack from `a` to `b`. -/
  val : ∀ (u : List (StendhalDiagram.Piece lam ν)) (a b : StendhalTriple lam ν),
    IsStack (u.map Sum.inl) a b → A
  /-- A stack over a stack has the product as its value. -/
  val_mul : ∀ {u u' a b c} (h : IsStack (u.map Sum.inl) b c) (h' : IsStack (u'.map Sum.inl) a b),
    val u b c h * val u' a b h' = val (u ++ u') a c (by rw [List.map_append]; exact h.append h')
  /-- Stacks that do not fit multiply to zero. -/
  val_mul_of_ne : ∀ {u u' a b b' c} (h : IsStack (u.map Sum.inl) b' c)
    (h' : IsStack (u'.map Sum.inl) a b), b' ≠ b → val u b' c h * val u' a b h' = 0
  /-- The straight diagrams add up to the unit. -/
  sum_nil : ∑ a : StendhalTriple lam ν, val [] a a rfl = 1
  /-- Exchanging the heights of two pieces keeps the value. -/
  val_exchange : ∀ {p q a b} (hp : IsStack (p.map Sum.inl) a b) (hq : IsStack (q.map Sum.inl) a b),
    StendhalDiagram.Exchange p q → val p a b hp = val q a b hq

end KLR.WStendhalDiagram
