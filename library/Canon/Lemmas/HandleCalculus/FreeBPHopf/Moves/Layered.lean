/-
Operations on layered states: the laws that make them a semantics of Kirby diagrams.
-/
import Mathlib.Logic.Equiv.Basic

/-!
# The laws of operations on layered states

A layered state has a row of ends, matched in pairs by chords.  It is acted on by crossings, new
chords, closings, doublings and erasures of a chord.  This file lists the laws of these operations
from which the invariance under the moves of Kirby diagrams follows formally.

## Main definitions

* `HandleCalculus.FreeBP.Gen`: crossings, minima, minima with an integral element and maxima.
* `HandleCalculus.FreeBP.LayeredOps`: the operations.
* `HandleCalculus.FreeBP.LayeredLaws`: their laws.
-/

universe u

namespace HandleCalculus.FreeBP

/-- An operation on adjacent ends: a crossing, the left strand over if the flag is true, a new
chord with the unit, a new chord with the integral element, or a maximum. -/
inductive Gen : Type
  | cross (over : Bool)
  | cup
  | lam
  | cap

namespace Gen

/-- The number of ends that an operation takes. -/
def arity : Gen → ℕ
  | cross _ => 2
  | cup => 0
  | lam => 0
  | cap => 2

/-- The number of ends that an operation gives. -/
def coarity : Gen → ℕ
  | cross _ => 2
  | cup => 2
  | lam => 2
  | cap => 0

end Gen

/-- The new name of a position `x` after the chord with ends `p < q` has been doubled. -/
def dblShift (p q x : ℕ) : ℕ :=
  if x < p then x else if x < q then x + 1 else x + 2

/-- The new name of a gap `x`, before the end `x`, after the chord with ends `p < q` has been
doubled. -/
def dblGap (p q x : ℕ) : ℕ :=
  if x ≤ p then x else if x ≤ q then x + 1 else x + 2

/-- The new name of a position or gap `x` after the chord with ends `p < q` has been erased. -/
def eraseShift (p q x : ℕ) : ℕ :=
  if x ≤ p then x else if x ≤ q then x - 1 else x - 2

/-- The ends `p` and `q` lie outside the ends used by the operation `g` at `i`. -/
def Apart (g : Gen) (i p q : ℕ) : Prop :=
  (p < i ∨ i + g.arity ≤ p) ∧ (q < i ∨ i + g.arity ≤ q)

/-- The new name of an end `p` outside an operation `g` at `i`. -/
def genShift (g : Gen) (i p : ℕ) : ℕ :=
  if p < i then p else p + g.coarity - g.arity

/-- Operations on layered states. -/
structure LayeredOps where
  /-- The states. -/
  St : Type u
  /-- The number of ends. -/
  size : St → ℕ
  /-- The other end of the chord at an end. -/
  mate : St → ℕ → ℕ
  /-- The operation of a generator at a position. -/
  act : Gen → ℕ → St → St
  /-- The chord with left end `p` is replaced by two parallel copies. -/
  dbl : ℕ → St → St
  /-- The chord with left end `p` is removed by the counit. -/
  erase : ℕ → St → St

namespace LayeredOps

variable (O : LayeredOps.{u})

/-- A crossing, the left strand over if the flag is true. -/
abbrev cross (o : Bool) : ℕ → O.St → O.St := O.act (.cross o)

/-- A minimum. -/
abbrev cup : ℕ → O.St → O.St := O.act .cup

/-- A minimum with an integral element. -/
abbrev lam : ℕ → O.St → O.St := O.act .lam

/-- A maximum. -/
abbrev cap : ℕ → O.St → O.St := O.act .cap

/-- The end `p` is the left end of its chord. -/
def IsLeftEnd (s : O.St) (p : ℕ) : Prop :=
  p < O.mate s p ∧ O.mate s p < O.size s

end LayeredOps

open LayeredOps in
/-- The laws of operations on layered states. -/
structure LayeredLaws (O : LayeredOps.{u}) : Prop where
  mate_mate (s : O.St) {x : ℕ} : x < O.size s → O.mate s (O.mate s x) = x
  size_act (g : Gen) (i : ℕ) (s : O.St) :
    i + g.arity ≤ O.size s → O.size (O.act g i s) = O.size s + g.coarity - g.arity
  size_dbl (p : ℕ) (s : O.St) : O.IsLeftEnd s p → O.size (O.dbl p s) = O.size s + 2
  size_erase (p : ℕ) (s : O.St) : O.IsLeftEnd s p → O.size (O.erase p s) = O.size s - 2
  mate_cross (o : Bool) (i : ℕ) (s : O.St) (x : ℕ) : i + 1 < O.size s → x < O.size s →
    O.mate (O.cross o i s) (Equiv.swap i (i + 1) x) = Equiv.swap i (i + 1) (O.mate s x)
  mate_act_apart (g : Gen) (i : ℕ) (s : O.St) (x : ℕ) : i + g.arity ≤ O.size s → x < O.size s →
    Apart g i x (O.mate s x) →
      O.mate (O.act g i s) (genShift g i x) = genShift g i (O.mate s x)
  mate_cup (i : ℕ) (s : O.St) : i ≤ O.size s →
    O.mate (O.cup i s) i = i + 1 ∧ O.mate (O.lam i s) i = i + 1
  mate_cap (i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s i ≠ i + 1 →
    O.mate (O.cap i s) (genShift .cap i (O.mate s i)) = genShift .cap i (O.mate s (i + 1))
  mate_dbl (p : ℕ) (s : O.St) : O.IsLeftEnd s p →
    O.mate (O.dbl p s) p = O.mate s p + 2 ∧ O.mate (O.dbl p s) (p + 1) = O.mate s p + 1 ∧
      ∀ x < O.size s, x ≠ p → x ≠ O.mate s p →
        O.mate (O.dbl p s) (dblShift p (O.mate s p) x) = dblShift p (O.mate s p) (O.mate s x)
  mate_erase (p : ℕ) (s : O.St) : O.IsLeftEnd s p → ∀ x < O.size s, x ≠ p → x ≠ O.mate s p →
    O.mate (O.erase p s) (eraseShift p (O.mate s p) x) = eraseShift p (O.mate s p) (O.mate s x)
  act_act (g g' : Gen) (i j : ℕ) (s : O.St) : i + g.arity ≤ j → j + g'.arity ≤ O.size s →
    O.act g' (j + g.coarity - g.arity) (O.act g i s) = O.act g i (O.act g' j s)
  cross_inv (o : Bool) (i : ℕ) (s : O.St) : i + 1 < O.size s →
    O.cross (!o) i (O.cross o i s) = s
  braid (i : ℕ) (s : O.St) : i + 2 < O.size s →
    O.cross true i (O.cross true (i + 1) (O.cross true i s)) =
      O.cross true (i + 1) (O.cross true i (O.cross true (i + 1) s))
  cup_slide (o : Bool) (i : ℕ) (s : O.St) : i < O.size s →
    O.cross o i (O.cross o (i + 1) (O.cup i s)) = O.cup (i + 1) s
  lam_slide (o : Bool) (i : ℕ) (s : O.St) : i < O.size s →
    O.cross o i (O.cross o (i + 1) (O.lam i s)) = O.lam (i + 1) s
  cap_slide (o : Bool) (i : ℕ) (s : O.St) : i + 2 < O.size s →
    O.cap (i + 1) (O.cross o i (O.cross o (i + 1) s)) = O.cap i s
  zigzag_left (i : ℕ) (s : O.St) : i < O.size s → O.cap (i + 1) (O.cup i s) = s
  zigzag_right (i : ℕ) (s : O.St) : i < O.size s → O.cap i (O.cup (i + 1) s) = s
  kink_side (i : ℕ) (s : O.St) : i < O.size s →
    O.cap (i + 1) (O.cross true i (O.cup (i + 1) s)) =
      O.cap i (O.cross true (i + 1) (O.cup i s))
  cap_lam (i : ℕ) (s : O.St) : i ≤ O.size s → O.cap i (O.lam i s) = s
  lam_absorb (i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s i = i + 1 →
    O.cap (i + 2) (O.lam (i + 1) s) = O.lam i (O.erase i s)
  lam_turn (i : ℕ) (s : O.St) : i ≤ O.size s →
    O.cap i (O.lam (i + 1) (O.cup i s)) = O.lam i s
  dbl_act (g : Gen) (i p : ℕ) (s : O.St) : O.IsLeftEnd s p → i + g.arity ≤ O.size s →
    Apart g i p (O.mate s p) →
      O.dbl (genShift g i p) (O.act g i s) = O.act g (dblGap p (O.mate s p) i) (O.dbl p s)
  erase_act (g : Gen) (i p : ℕ) (s : O.St) : O.IsLeftEnd s p → i + g.arity ≤ O.size s →
    Apart g i p (O.mate s p) →
      O.erase (genShift g i p) (O.act g i s) = O.act g (eraseShift p (O.mate s p) i) (O.erase p s)
  dbl_cross_left (o : Bool) (p : ℕ) (s : O.St) : O.IsLeftEnd s p → p + 1 < O.mate s p →
    O.dbl (p + 1) (O.cross o p s) = O.cross o p (O.cross o (p + 1) (O.dbl p s))
  dbl_cross_left' (o : Bool) (p : ℕ) (s : O.St) : O.IsLeftEnd s (p + 1) →
    O.mate s (p + 1) ≠ p →
    O.dbl p (O.cross o p s) = O.cross o (p + 1) (O.cross o p (O.dbl (p + 1) s))
  dbl_cross_right (o : Bool) (p q : ℕ) (s : O.St) : O.mate s p = q → p < q → q + 1 < O.size s →
    O.dbl p (O.cross o q s) = O.cross o (q + 1) (O.cross o (q + 2) (O.dbl p s))
  dbl_cup (i : ℕ) (s : O.St) : i ≤ O.size s → O.dbl i (O.cup i s) = O.cup (i + 1) (O.cup i s)
  dbl_assoc (p : ℕ) (s : O.St) : O.IsLeftEnd s p →
    O.dbl p (O.dbl p s) = O.dbl (p + 1) (O.dbl p s)
  dbl_twist (o : Bool) (p : ℕ) (s : O.St) : O.IsLeftEnd s p →
    O.cross o p (O.dbl p s) = O.cross o (O.mate s p + 1) (O.dbl p s)
  dbl_cap_left (p : ℕ) (s : O.St) : O.IsLeftEnd s p →
    O.cap p (O.dbl p s) = O.cup (O.mate s p - 1) (O.erase p s)
  dbl_cap_right (p : ℕ) (s : O.St) : O.IsLeftEnd s p →
    O.cap (O.mate s p + 1) (O.dbl p s) = O.cup p (O.erase p s)
  dbl_close (p : ℕ) (s : O.St) : p + 1 < O.size s → O.mate s p = p + 1 →
    O.cap (p + 1) (O.dbl p s) = O.cup p (O.cap p s)
  erase_dbl_outer (p : ℕ) (s : O.St) : O.IsLeftEnd s p → O.erase p (O.dbl p s) = s
  erase_dbl_inner (p : ℕ) (s : O.St) : O.IsLeftEnd s p → O.erase (p + 1) (O.dbl p s) = s
  erase_cross_left (o : Bool) (p : ℕ) (s : O.St) : O.IsLeftEnd s p → p + 1 < O.mate s p →
    O.erase (p + 1) (O.cross o p s) = O.erase p s
  erase_cross_left' (o : Bool) (p : ℕ) (s : O.St) : O.IsLeftEnd s (p + 1) →
    O.mate s (p + 1) ≠ p → O.erase p (O.cross o p s) = O.erase (p + 1) s
  erase_cross_right (o : Bool) (p q : ℕ) (s : O.St) : O.mate s p = q → p < q →
    q + 1 < O.size s → O.erase p (O.cross o q s) = O.erase p s
  erase_cup (i : ℕ) (s : O.St) : i ≤ O.size s → O.erase i (O.cup i s) = s
  dbl_dbl (p p' : ℕ) (s : O.St) : O.IsLeftEnd s p → O.IsLeftEnd s p' → p ≠ p' →
    O.dbl (dblShift p (O.mate s p) p') (O.dbl p s) =
      O.dbl (dblShift p' (O.mate s p') p) (O.dbl p' s)
  erase_dbl (p p' : ℕ) (s : O.St) : O.IsLeftEnd s p → O.IsLeftEnd s p' → p ≠ p' →
    O.erase (dblShift p (O.mate s p) p') (O.dbl p s) =
      O.dbl (eraseShift p' (O.mate s p') p) (O.erase p' s)
  erase_erase (p p' : ℕ) (s : O.St) : O.IsLeftEnd s p → O.IsLeftEnd s p' → p ≠ p' →
    O.erase (eraseShift p (O.mate s p) p') (O.erase p s) =
      O.erase (eraseShift p' (O.mate s p') p) (O.erase p' s)
  dbl_merge_separate (a i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s i = a → a < i →
    i + 1 < O.mate s (i + 1) →
    O.dbl a (O.cap i s) = O.cap (i + 1) (O.cap (i + 2) (O.dbl (i + 3) (O.dbl a s)))
  dbl_merge_nested (i : ℕ) (s : O.St) : i + 1 < O.size s → i + 1 < O.mate s (i + 1) →
    O.mate s (i + 1) < O.mate s i →
    O.dbl (O.mate s (i + 1) - 2) (O.cap i s) =
      O.cap i (O.cap (i + 1) (O.dbl (i + 2) (O.dbl i s)))
  dbl_merge_linked (b i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s (i + 1) = b → b < i →
    i + 1 < O.mate s i →
    O.dbl b (O.cap i s) = O.cap (i + 1) (O.cap (i + 2) (O.dbl (i + 1) (O.dbl b s)))
  erase_merge_separate (a i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s i = a → a < i →
    i + 1 < O.mate s (i + 1) →
    O.erase a (O.cap i s) = O.erase (i - 1) (O.erase a s)
  erase_merge_linked (b i : ℕ) (s : O.St) : i + 1 < O.size s → O.mate s (i + 1) = b → b < i →
    i + 1 < O.mate s i →
    O.erase b (O.cap i s) = O.erase (i - 1) (O.erase b s)

end HandleCalculus.FreeBP
