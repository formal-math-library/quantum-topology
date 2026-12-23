import Canon.Lemmas.Graph.Transfer.Basic
import Canon.Lemmas.JonesDichotomy.CodeOps

/-!
# The counting network of a formula as a word of letters on a row of sites

The network of a formula in conjunctive normal form (`JonesDichotomy.cnfNet`) is a list of
operators on bits. Here every operator becomes a word of letters (`Graph.Transfer.Letter`) on a
row of sites `t b t b … t`, the bit `i` at the site `2 i + 1` between the teeth `2 i` and
`2 i + 2`. The letters are data: a letter is a kind, a site and a class, and the word of an
operator is read from a table of nine words on the cell `t b t b t`: six for the operators of
one bit, two for the equality and the disjunction of two neighbouring bits and one for the
exchange of two neighbouring bits. An operator of two bits that are not neighbours is routed:
the upper bit is brought down next to the lower one by exchanges, and back.

## Main definitions

* `Graph.Transfer.RawLetter`, `Graph.Transfer.RawLetter.toLetter`: a letter as numbers, and the
  letter it stands for on a row of `m` sites with `r` classes.
* `Graph.Transfer.place`: a word moved along the row.
* `Graph.Transfer.opWord`, `Graph.Transfer.netWord`: the word of a code operator and of a list
  of code operators, for a table of cell words.
-/

namespace Graph.Transfer

open JonesDichotomy

/-- A letter of a word on a row of sites, as numbers: `(false, p, c)` is an edge of the class
`c` between the sites `p` and `p + 1`, and `(true, p, c)` a new vertex over the site `p`, joined
to the old one by an edge of the class `c`. -/
abbrev RawLetter : Type := Bool × ℕ × ℕ

/-- The letter on a row of `m` sites with `r` classes that a letter written as numbers stands
for. -/
def RawLetter.toLetter (m r : ℕ) [NeZero m] [NeZero r] (l : RawLetter) :
    Letter (Fin m) (Fin r) :=
  if l.1 then .lift (Fin.ofNat m l.2.1) (Fin.ofNat r l.2.2)
  else .edge (Fin.ofNat m l.2.1) (Fin.ofNat m (l.2.1 + 1)) (Fin.ofNat r l.2.2)

/-- A word moved along the row by `s` sites. -/
def place (s : ℕ) (w : List RawLetter) : List RawLetter :=
  w.map fun l => (l.1, l.2.1 + s, l.2.2)

/-- The word of a code operator on the row `t b t b … t` of `B` bits, for a table `T` of words
on the cell `t b t b t` of five sites `0, …, 4`; the first letter acts first. The words `T k`,
`k < 6`, are those of the operators of kind `k` on the bit of the site `1` beside the tooth `0`;
`T 6` and `T 7` those of the equality and the disjunction of the bits of the sites `1` and `3`;
`T 8` exchanges these two bits. An operator of one bit `a` is its cell word at the sites `2 a`,
`2 a + 1`. An equality or a disjunction of two bits is its cell word at the lower bit `lo` and
the bit `lo + 1`, between the exchanges that bring the upper bit down to `lo + 1` and the same
exchanges in the opposite order. -/
def opWord (T : Fin 9 → List RawLetter) (B : ℕ) (op : CodeOp) : List RawLetter :=
  if (op.1 : ℕ) < 6 then place (2 * op.2.1) (T op.1.castSucc)
  else
    (((List.range B).filter fun j => min op.2.1 op.2.2 < j ∧ j < max op.2.1 op.2.2).reverse.flatMap
        fun j => place (2 * j) (T 8)) ++
      place (2 * min op.2.1 op.2.2) (T op.1.castSucc) ++
      ((List.range B).filter fun j => min op.2.1 op.2.2 < j ∧ j < max op.2.1 op.2.2).flatMap
        fun j => place (2 * j) (T 8)

/-- The word of a list of code operators on the row of `B` bits, for a table of cell words; the
first letter acts first. -/
def netWord (T : Fin 9 → List RawLetter) (B : ℕ) (ops : List CodeOp) : List RawLetter :=
  ops.flatMap (opWord T B)

end Graph.Transfer
