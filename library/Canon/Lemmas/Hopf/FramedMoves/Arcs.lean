/-
Systems of arcs above a row of places, with products of elements of a Hopf algebra along them.
-/
import Canon.Lemmas.Hopf.QuantumTrace

/-!
# Systems of arcs

The part of a tangle diagram above a horizontal line, read from the top down, consists of arcs whose
two ends lie on the line.  For the universal invariant only the pairing of the ends and the product
of the elements along each arc matter.  This file records these data and the effect of the pieces
that are read next: elements on the strands, a crossing, a maximum and a minimum.

The places of the line are numbered from the left by `0, 1, 2, …`.  Only the first `N` of them carry
ends of the diagram; the other places carry arcs of a fixed shape, so that no place is without arc.

## Main definitions

* `Supplements.FramedMoves.Arcs`: a system of arcs.
* `Arcs.attach`, `Arcs.cross`, `Arcs.cap`, `Arcs.cup`: the pieces read next.
* `Arcs.put`: another product on one arc.
* `Arcs.Valid`: the conditions on a system of arcs that comes from a diagram.
-/

open HopfAlgebra Hopf

namespace Supplements.FramedMoves

/-! ### Maps of places -/

/-- The exchange of the places `b` and `b + 1`. -/
def exch (b a : ℕ) : ℕ := if a = b then b + 1 else if a = b + 1 then b else a

/-- The place of the end number `a` after two new places `b` and `b + 1` have been inserted. -/
def ins (b a : ℕ) : ℕ := if a < b then a else a + 2

/-- The place of the end number `a` after the places `b` and `b + 1` have been removed. -/
def del (b a : ℕ) : ℕ := if a < b then a else a - 2

/-- Exchanging two places twice changes nothing. -/
theorem exch_exch (b a : ℕ) : exch b (exch b a) = a := by
  unfold exch; split_ifs <;> omega

/-- Exchanging two of the first `N` places keeps these places. -/
theorem exch_lt {b N : ℕ} (h : b + 1 < N) (a : ℕ) : exch b a < N ↔ a < N := by
  unfold exch; split_ifs <;> omega

/-! ### Systems of arcs -/

/-- A system of arcs above the places `0, 1, 2, …` of a line.  The arc with one end at the place `a`
has its other end at the place `mate a`, and `word a` is the product of the elements on it when it
is followed from `a` to `mate a`, taken in the order opposite to this direction. -/
@[ext] structure Arcs (A : Type*) where
  /-- The other end of the arc at a place. -/
  mate : ℕ → ℕ
  /-- The product of the elements on the arc at a place. -/
  word : ℕ → A

namespace Arcs

section Pieces

variable {A : Type*} [Ring A]

/-- A crossing of the strands at the places `b` and `b + 1` is read, without elements on it. -/
def cross (b : ℕ) (s : Arcs A) : Arcs A where
  mate a := exch b (s.mate (exch b a))
  word a := s.word (exch b a)

/-- The arcs at the places `p` and `q` are joined to one, which carries the element `g` where it is
run through from `p` to `q`. -/
def join (g : A) (p q : ℕ) (s : Arcs A) : Arcs A where
  mate a := if s.mate a = p then s.mate q else if s.mate a = q then s.mate p else s.mate a
  word a := if s.mate a = p then s.word q * g * s.word a
    else if s.mate a = q then s.word p * s.word a else s.word a

/-- A minimum at the places `b` and `b + 1` is read, with the element `g` where it is run through
from left to right; the places to its right move two steps to the left. -/
def cup (g : A) (b : ℕ) (s : Arcs A) : Arcs A where
  mate a := del b ((s.join g b (b + 1)).mate (ins b a))
  word a := (s.join g b (b + 1)).word (ins b a)

end Pieces

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- An element `m a` is put on the strand at every place `a`.  It enters the products as it is
where the strand runs down, and by its antipode where the strand runs up. -/
noncomputable def attach (m : ℕ → A) (s : Arcs A) : Arcs A where
  mate := s.mate
  word a := m (s.mate a) * s.word a * antipode k (m a)

/-- A maximum at the new places `b` and `b + 1` is read, with the inverse of `g`, its antipode,
where it is run through from left to right; the places to its right move two steps to the right. -/
noncomputable def cap (g : A) (b : ℕ) (s : Arcs A) : Arcs A where
  mate a := if a = b then b + 1 else if a = b + 1 then b else ins b (s.mate (del b a))
  word a := if a = b then antipode k g else if a = b + 1 then 1 else s.word (del b a)

/-- The arc at the place `p` gets the product `y`, and the product that follows from it in the other
direction. -/
noncomputable def put (g : A) (p : ℕ) (y : A) (s : Arcs A) : Arcs A where
  mate := s.mate
  word a := if a = p then y else if a = s.mate p then antipode k (y * g) else s.word a

/-- The conditions on a system of arcs that comes from a diagram with `N` ends on the line: the arcs
pair different places, the first `N` places among themselves, and the two products along an arc
determine each other. -/
structure Valid (g : A) (N : ℕ) (s : Arcs A) : Prop where
  /-- The other end of the arc at `mate a` is `a`. -/
  mate_mate : ∀ a, s.mate (s.mate a) = a
  /-- The two ends of an arc are different. -/
  mate_ne : ∀ a, s.mate a ≠ a
  /-- The first `N` places are joined among themselves. -/
  mate_lt : ∀ a, a < N → s.mate a < N
  /-- The product along an arc in the other direction. -/
  word_mate : ∀ a, s.word (s.mate a) = antipode k (s.word a * g)

variable {k} {g : A} {N : ℕ} {s : Arcs A}

/-- Reversing an arc twice gives its product back. -/
theorem antipode_antipode_mul_mul (hg : IsPivotalElem k g) (y : A) :
    antipode k (antipode k (y * g) * g) = y := by
  rw [antipode_mul_antidistrib, hg.antipode_antipode, ← mul_assoc, ← mul_assoc,
    hg.antipode_mul_cancel, one_mul, mul_assoc, hg.mul_antipode_cancel, mul_one]

/-- Elements on the strands keep the conditions. -/
theorem Valid.attach (hg : IsPivotalElem k g) (hs : Valid k g N s) (m : ℕ → A) :
    Valid k g N (s.attach k m) where
  mate_mate := hs.mate_mate
  mate_ne := hs.mate_ne
  mate_lt := hs.mate_lt
  word_mate a := by
    simp only [Arcs.attach, hs.mate_mate, hs.word_mate, antipode_mul_antidistrib,
      hg.antipode_antipode]
    simp only [← mul_assoc, hg.antipode_mul_cancel, one_mul]

/-- Another product on an arc keeps the conditions. -/
theorem Valid.put (hg : IsPivotalElem k g) (hs : Valid k g N s) (p : ℕ) (y : A) :
    Valid k g N (s.put k g p y) where
  mate_mate := hs.mate_mate
  mate_ne := hs.mate_ne
  mate_lt := hs.mate_lt
  word_mate a := by
    have h1 := hs.mate_ne p
    have h2 := hs.mate_mate a
    have h3 := hs.mate_mate p
    have h4 := hs.word_mate a
    have h5 := antipode_antipode_mul_mul hg y
    simp only [Arcs.put]
    grind

/-- A crossing keeps the conditions. -/
theorem Valid.cross (hs : Valid k g N s) {b : ℕ} (hb : b + 1 < N) : Valid k g N (s.cross b) where
  mate_mate a := by simp [Arcs.cross, exch_exch, hs.mate_mate]
  mate_ne a h := hs.mate_ne (exch b a) (by
    rw [← exch_exch b (s.mate _)]
    exact congrArg (exch b) h)
  mate_lt a ha := (exch_lt hb _).2 (hs.mate_lt _ ((exch_lt hb _).2 ha))
  word_mate a := by simp [Arcs.cross, exch_exch, hs.word_mate]

/-- A maximum keeps the conditions, with two more places. -/
theorem Valid.cap (hg : IsPivotalElem k g) (hs : Valid k g N s) {b : ℕ} (hb : b ≤ N) :
    Valid k g (N + 2) (s.cap k g b) where
  mate_mate a := by
    have h1 := hs.mate_mate (del b a)
    simp only [Arcs.cap]
    unfold ins del at *
    grind
  mate_ne a := by
    have h1 := hs.mate_ne (del b a)
    simp only [Arcs.cap]
    unfold ins del at *
    grind
  mate_lt a ha := by
    have h1 := hs.mate_lt (del b a)
    simp only [Arcs.cap]
    unfold ins del at *
    grind
  word_mate a := by
    have h1 := hs.word_mate (del b a)
    have h2 := hg.antipode_mul_cancel
    simp only [Arcs.cap]
    unfold ins del at *
    grind [antipode_one]

/-- A minimum that joins two different arcs keeps the conditions, with two places less. -/
theorem Valid.cup (hg : IsPivotalElem k g) (hs : Valid k g (N + 2) s) {b : ℕ} (hb : b ≤ N)
    (hl : s.mate b ≠ b + 1) : Valid k g N (s.cup g b) where
  mate_mate a := by
    have h1 := hs.mate_mate (ins b a)
    have h2 := hs.mate_mate b
    have h3 := hs.mate_mate (b + 1)
    have h4 := hs.mate_ne b
    have h5 := hs.mate_ne (b + 1)
    simp only [Arcs.cup, Arcs.join]
    unfold ins del at *
    grind
  mate_ne a := by
    have h1 := hs.mate_mate (ins b a)
    have h1' := hs.mate_ne (ins b a)
    have h2 := hs.mate_mate b
    have h3 := hs.mate_mate (b + 1)
    have h4 := hs.mate_ne b
    have h5 := hs.mate_ne (b + 1)
    simp only [Arcs.cup, Arcs.join]
    unfold ins del at *
    grind
  mate_lt a ha := by
    have h1 := hs.mate_lt (ins b a)
    have h2 := hs.mate_mate b
    have h3 := hs.mate_mate (b + 1)
    have h4 := hs.mate_ne b
    have h5 := hs.mate_ne (b + 1)
    have h6 := hs.mate_lt b
    have h7 := hs.mate_lt (b + 1)
    simp only [Arcs.cup, Arcs.join]
    unfold ins del at *
    grind
  word_mate a := by
    have h1 := hs.mate_mate (ins b a)
    have h1' := hs.mate_ne (ins b a)
    have h1'' := hs.word_mate (ins b a)
    have h2 := hs.mate_mate b
    have h3 := hs.mate_mate (b + 1)
    have h4 := hs.mate_ne b
    have h5 := hs.mate_ne (b + 1)
    have h6 := hs.word_mate b
    have h7 := hs.word_mate (b + 1)
    have h8 : ∀ x y : A,
        antipode k (x * g * y * g) = antipode k (y * g) * antipode k (x * g) := fun x y => by
      simp only [antipode_mul_antidistrib, mul_assoc]
    have h9 : ∀ x y : A,
        antipode k (x * y * g) = antipode k (y * g) * g * antipode k (x * g) := fun x y => by
      simp only [antipode_mul_antidistrib, mul_assoc]
      rw [← mul_assoc g, hg.mul_antipode_cancel, one_mul]
    simp only [Arcs.cup, Arcs.join]
    unfold ins del at *
    grind

end Arcs

end Supplements.FramedMoves
