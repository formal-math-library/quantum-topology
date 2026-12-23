/-
Cabled braid words on bundles of varying sizes.
-/
import Canon.Lemmas.Braid.BlockCrossing

/-!
# Cables with sizes attached to the positions

A letter `(i, b)` of a word exchanges the bundles at the positions `i` and `i + 1`, which have
`sz i` and `sz (i + 1)` strands; a size may be zero, and then the bundle is deleted.  The word
becomes a braid on a fixed number `N` of strands, so that sublinks need no renumbering.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Cable

open Braid

/-- The exchange of the positions `i` and `i + 1`. -/
def swapPos (i : ℕ) : ℕ ≃ ℕ := Equiv.swap i (i + 1)

/-- The first strand of the bundle at the position `i`. -/
def offset (sz : ℕ → ℕ) (i : ℕ) : ℕ := ∑ p ∈ Finset.range i, sz p

/-- The braid of one letter. -/
def letterBraid (N : ℕ) (sz : ℕ → ℕ) (l : ℕ × Bool) : BraidGroup N :=
  cond l.2
    (ArtinFamily.blockProd (ArtinFamily.shift (offset sz l.1) (BraidGroup.σNat N))
      (sz (l.1 + 1)) (sz l.1))
    (ArtinFamily.blockProd (ArtinFamily.shift (offset sz l.1) (BraidGroup.σNat N))
      (sz l.1) (sz (l.1 + 1)))⁻¹

/-- The sizes below a word. -/
def sizesAfter {α : Type*} : List (ℕ × Bool) → (ℕ → α) → ℕ → α
  | [], f => f
  | l :: w, f => sizesAfter w (f ∘ swapPos l.1)

/-- The braid of a word on bundles of `sz p` strands. -/
def wordBraid (N : ℕ) : List (ℕ × Bool) → (ℕ → ℕ) → BraidGroup N
  | [], _ => 1
  | l :: w, sz => letterBraid N sz l * wordBraid N w (sz ∘ swapPos l.1)

/-- The braid of a concatenation. -/
theorem wordBraid_append (N : ℕ) : ∀ (u w : List (ℕ × Bool)) (sz : ℕ → ℕ),
    wordBraid N (u ++ w) sz = wordBraid N u sz * wordBraid N w (sizesAfter u sz)
  | [], _, _ => (one_mul _).symm
  | _ :: u, w, _ => by
    rw [List.cons_append, wordBraid, wordBraid, wordBraid_append N u w, sizesAfter, mul_assoc]

/-- The permutation of the positions under a word: the position above of the strand that is at
`p` below. -/
def wordPerm (w : List (ℕ × Bool)) : Equiv.Perm ℕ := (w.map fun l => swapPos l.1).prod

/-- The sizes below a word are the sizes above read through its permutation. -/
theorem sizesAfter_eq {α : Type*} : ∀ (w : List (ℕ × Bool)) (f : ℕ → α),
    sizesAfter w f = f ∘ wordPerm w
  | [], _ => rfl
  | l :: w, f => by
    rw [sizesAfter, sizesAfter_eq w]
    rfl

/-- The letters of the crossing of `a` strands from the position `o` with the next `b` strands, in
the order of `ArtinFamily.blockProd`. -/
def gridWord (o a b : ℕ) : List ℕ :=
  (List.range a).flatMap fun j => (List.range b).reverse.map fun d => o + j + d

/-- The letters of one letter when the position `p` is split into `parts p` positions. -/
def expandLetter (parts : ℕ → ℕ) (l : ℕ × Bool) : List (ℕ × Bool) :=
  cond l.2 ((gridWord (offset parts l.1) (parts (l.1 + 1)) (parts l.1)).map fun i => (i, true))
    ((gridWord (offset parts l.1) (parts l.1) (parts (l.1 + 1))).reverse.map fun i => (i, false))

/-- The word when the position `p` above is split into `parts p` positions. -/
def expandWord : List (ℕ × Bool) → (ℕ → ℕ) → List (ℕ × Bool)
  | [], _ => []
  | l :: w, parts => expandLetter parts l ++ expandWord w (parts ∘ swapPos l.1)

/-- The letters of a word exchange positions below `k`. -/
def IsWordOn (k : ℕ) (w : List (ℕ × Bool)) : Prop := ∀ l ∈ w, l.1 + 1 < k

/-- One move between words on `k` positions that does not lengthen them: distant letters
commute, neighbouring letters of one sign satisfy the braid relation, and a letter and its inverse
cancel. -/
inductive WordMove (k : ℕ) : List (ℕ × Bool) → List (ℕ × Bool) → Prop
  | comm (u v : List (ℕ × Bool)) (l l' : ℕ × Bool) (h : l.1 + 2 ≤ l'.1 ∨ l'.1 + 2 ≤ l.1) :
      WordMove k (u ++ l :: l' :: v) (u ++ l' :: l :: v)
  | braid (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool) :
      WordMove k (u ++ (i, b) :: (i + 1, b) :: (i, b) :: v)
        (u ++ (i + 1, b) :: (i, b) :: (i + 1, b) :: v)
  | braid_symm (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool) :
      WordMove k (u ++ (i + 1, b) :: (i, b) :: (i + 1, b) :: v)
        (u ++ (i, b) :: (i + 1, b) :: (i, b) :: v)
  | cancel (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool) :
      WordMove k (u ++ (i, b) :: (i, !b) :: v) (u ++ v)

/-- The two words differ in the sign of one letter. -/
inductive SignFlip : List (ℕ × Bool) → List (ℕ × Bool) → Prop
  | flip (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool) :
      SignFlip (u ++ (i, b) :: v) (u ++ (i, !b) :: v)

end LMOV.Cable
