import Canon.Lemmas.RAM.Code

/-!
# A program for the left-canonical form of Birman, Ko and Lee

The statements, in the language of `Canon.Lemmas.RAM.Code`, of the algorithm of Birman, Ko and Lee
for the left-canonical form of a word in the band generators. Canonical factors are stored as
tables of their permutations. The word is read from the right; its state is an exponent of `δ` and
a list of canonical factors, one for each letter read. The canonical factor of a new letter is
pushed through the list from the left: for a canonical factor `C` and the next factor `A`, the
greatest common prefix `t` of `A` and of the complement `C⁻¹ * δ` is found from the cycles of the
two permutations, `C * t` takes the place of `A`, and `t⁻¹ * A` is pushed further. Each such step
takes a number of instructions that is linear in `n`.

Only the text of the program is here; what it computes and how long it runs is proved in the other
files of this folder.

## Variables

`0`: the number `n` of strands; `1`: the number of letters; `2`: the exponent of `δ`; `3`: the
number of letters still to be read; `4`: the number of inverse letters read, modulo `n`; `5`: the
number of factors; `7`, `8`: the strands of a letter; `9`: its sign, and then `0` for a generator
and `1` for an inverse; `10`: the number of a factor; `11`: the place of its table; `12`: a
counter; `13`, …, `18`: values in transit; `19`: the number of letters of a factor; `20`: the next
free place of the output; `21`: the number of factors of the output; `22`: the number of letters
of the first of the two words.

## Arrays

`0`: the letters of two words, three entries each; `1`: the tables of the factors, one after the
other; `2`: the inverse table of the canonical factor that is pushed through the factors; `3`,
`4`: the labels of the cycles of two tables; `5`: the inverse table of a greatest common prefix;
`6`: a table in transit; `7`: for each pair of labels, the last strand seen with these labels;
`8`: the output; `9`: the letters of the word that is read.
-/

namespace FurtherTheorems.BandWordProblem

open RAM

/-- The statement `body` is carried out for the values `0, …, n - 1` of the variable `12`, where
`n` is the value of the variable `0`. -/
def forStrands (body : Stmt) : Stmt :=
  Stmt.seq (Stmt.set 12 (Atom.const 0))
    (Stmt.loop Cmp.lt (Atom.var 12) (Atom.var 0)
      (Stmt.seq body (Stmt.op 12 Op.add (Atom.var 12) (Atom.const 1))))

/-- The number of the letter of the two words that becomes the letter with the number in the
variable `12` of the product of the inverse of the first word and the second word is written to the
variable `13`, and the sign by which its exponent has to be multiplied to the variable `18`. -/
def sourceLetter : Stmt :=
  Stmt.block [
    Stmt.set 13 (Atom.var 12),
    Stmt.set 18 (Atom.const 1),
    Stmt.ite Cmp.lt (Atom.var 12) (Atom.var 22)
      (Stmt.block [
        Stmt.op 13 Op.sub (Atom.var 22) (Atom.var 12),
        Stmt.op 13 Op.sub (Atom.var 13) (Atom.const 1),
        Stmt.set 18 (Atom.const (-1))])
      Stmt.skip]

/-- The letter with the number in the variable `13` of the array `0` becomes the letter with the
number in the variable `12` of the array `9`; its exponent is multiplied by the variable `18`. -/
def copyLetter : Stmt :=
  Stmt.block [
    Stmt.op 13 Op.mul (Atom.var 13) (Atom.const 3),
    Stmt.op 14 Op.mul (Atom.var 12) (Atom.const 3),
    Stmt.load 15 0 (Atom.var 13),
    Stmt.store 9 (Atom.var 14) (Atom.var 15),
    Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
    Stmt.op 14 Op.add (Atom.var 14) (Atom.const 1),
    Stmt.load 15 0 (Atom.var 13),
    Stmt.store 9 (Atom.var 14) (Atom.var 15),
    Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
    Stmt.op 14 Op.add (Atom.var 14) (Atom.const 1),
    Stmt.load 15 0 (Atom.var 13),
    Stmt.op 15 Op.mul (Atom.var 15) (Atom.var 18),
    Stmt.store 9 (Atom.var 14) (Atom.var 15)]

/-- The letters of the product of the inverse of the first word and the second word are written
to the array `9`: the letters of the first word are taken in the opposite order and with the
opposite sign, and are followed by the letters of the second word. -/
def joinWords : Stmt :=
  Stmt.block [
    Stmt.set 12 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 12) (Atom.var 1) (Stmt.block [
      sourceLetter,
      copyLetter,
      Stmt.op 12 Op.add (Atom.var 12) (Atom.const 1)])]

/-- The letter with the number in the variable `3` is loaded: its strands go to the variables `7`
and `8`, and its sign to the variable `9`. -/
def loadLetter : Stmt :=
  Stmt.block [
    Stmt.op 13 Op.mul (Atom.var 3) (Atom.const 3),
    Stmt.load 7 9 (Atom.var 13),
    Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
    Stmt.load 8 9 (Atom.var 13),
    Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
    Stmt.load 9 9 (Atom.var 13)]

/-- One strand of a letter, in the variable `x` and numbered from `1`, is renumbered from `0` and
lowered cyclically by the number in the variable `4`. -/
def lowerStrand (x : ℕ) : Stmt :=
  Stmt.block [
    Stmt.op x Op.sub (Atom.var x) (Atom.const 1),
    Stmt.op x Op.sub (Atom.var x) (Atom.var 4),
    Stmt.ite Cmp.lt (Atom.var x) (Atom.const 0)
      (Stmt.op x Op.add (Atom.var x) (Atom.var 0)) Stmt.skip]

/-- The sign in the variable `9` becomes `0` for a generator and `1` for an inverse; the latter
lowers the exponent of `δ` by one. -/
def readSign : Stmt :=
  Stmt.ite Cmp.lt (Atom.var 9) (Atom.const 0)
    (Stmt.block [
      Stmt.set 9 (Atom.const 1),
      Stmt.op 2 Op.sub (Atom.var 2) (Atom.const 1),
      Stmt.op 4 Op.add (Atom.var 4) (Atom.const 1),
      Stmt.ite Cmp.eq (Atom.var 4) (Atom.var 0) (Stmt.set 4 (Atom.const 0)) Stmt.skip])
    (Stmt.set 9 (Atom.const 0))

/-- The letter with the number in the variable `3` is read: its strands, moved across the power of
`δ` in front of the factors, go to the variables `7` and `8`; the variable `9` becomes `0` for a
generator and `1` for an inverse, which lowers the exponent of `δ` by one. -/
def decode : Stmt :=
  Stmt.block [loadLetter, lowerStrand 7, lowerStrand 8, readSign]

/-- The inverse table of the canonical factor of a letter is written to the array `2`: for the
band generator `a` of the strands in the variables `7` and `8`, that of `a` if the variable `9`
is `0`, and that of `δ * a⁻¹` if it is `1`. -/
def fillLetter : Stmt :=
  forStrands (Stmt.block [
    Stmt.op 13 Op.add (Atom.var 12) (Atom.var 9),
    Stmt.ite Cmp.eq (Atom.var 13) (Atom.var 0) (Stmt.set 13 (Atom.const 0)) Stmt.skip,
    Stmt.ite Cmp.eq (Atom.var 13) (Atom.var 7) (Stmt.set 13 (Atom.var 8))
      (Stmt.ite Cmp.eq (Atom.var 13) (Atom.var 8) (Stmt.set 13 (Atom.var 7)) Stmt.skip),
    Stmt.store 2 (Atom.var 12) (Atom.var 13)])

/-- The table of the complement `C⁻¹ * δ` is written to the array `6`, for the canonical factor
`C` with its inverse table in the array `2`. -/
def complementTable : Stmt :=
  forStrands (Stmt.block [
    Stmt.ite Cmp.eq (Atom.var 12) (Atom.const 0) (Stmt.set 13 (Atom.var 0))
      (Stmt.set 13 (Atom.var 12)),
    Stmt.op 13 Op.sub (Atom.var 13) (Atom.const 1),
    Stmt.load 14 2 (Atom.var 13),
    Stmt.store 6 (Atom.var 12) (Atom.var 14)])

/-- The cycles of the table that the array `r` holds from the place `o` on are labelled: the least
strand of the cycle of each strand is written to the array `r'`. -/
def labelCycles (r r' : ℕ) (o : Atom) : Stmt :=
  forStrands (Stmt.block [
    Stmt.op 13 Op.add (Atom.var 12) o,
    Stmt.load 14 r (Atom.var 13),
    Stmt.ite Cmp.lt (Atom.var 14) (Atom.var 12) (Stmt.load 14 r' (Atom.var 14))
      (Stmt.set 14 (Atom.var 12)),
    Stmt.store r' (Atom.var 12) (Atom.var 14)])

/-- The test of a round of `meetTable` and the insertion of the strand in the variable `12`: if
the strand in the variable `16` comes before it and has the same two labels, then the next strand
after that strand becomes the strand in the variable `12`, and the previous next strand goes to
the variable `17`. -/
def insertStrand : Stmt :=
  Stmt.ite Cmp.ge (Atom.var 16) (Atom.const 0)
    (Stmt.ite Cmp.lt (Atom.var 16) (Atom.var 12)
      (Stmt.block [
        Stmt.load 18 3 (Atom.var 16),
        Stmt.ite Cmp.eq (Atom.var 18) (Atom.var 13)
          (Stmt.block [
            Stmt.load 18 4 (Atom.var 16),
            Stmt.ite Cmp.eq (Atom.var 18) (Atom.var 14)
              (Stmt.block [
                Stmt.load 17 5 (Atom.var 16),
                Stmt.store 5 (Atom.var 16) (Atom.var 12)])
              Stmt.skip])
          Stmt.skip])
      Stmt.skip)
    Stmt.skip

/-- The inverse table of the greatest common prefix of two canonical factors is written to the
array `5`; the arrays `3` and `4` hold the labels of their cycles. The strands are taken in
increasing order, and each is inserted into the cycle of its two labels behind the last strand with
these labels, which is kept in the array `7`. -/
def meetTable : Stmt :=
  forStrands (Stmt.block [
    Stmt.load 13 3 (Atom.var 12),
    Stmt.load 14 4 (Atom.var 12),
    Stmt.op 15 Op.mul (Atom.var 13) (Atom.var 0),
    Stmt.op 15 Op.add (Atom.var 15) (Atom.var 14),
    Stmt.load 16 7 (Atom.var 15),
    Stmt.store 7 (Atom.var 15) (Atom.var 12),
    Stmt.set 17 (Atom.var 12),
    insertStrand,
    Stmt.store 5 (Atom.var 12) (Atom.var 17)])

/-- The array `r'` receives the table that sends `5[r[i]]` to `i`, for the table that the array
`r` holds from the place `o` on. -/
def scatter (r r' : ℕ) (o : Atom) : Stmt :=
  forStrands (Stmt.block [
    Stmt.op 13 Op.add (Atom.var 12) o,
    Stmt.load 14 r (Atom.var 13),
    Stmt.load 14 5 (Atom.var 14),
    Stmt.store r' (Atom.var 14) (Atom.var 12)])

/-- The array `6` is copied to the factor at the place in the variable `11`. -/
def storeFactor : Stmt :=
  forStrands (Stmt.block [
    Stmt.load 14 6 (Atom.var 12),
    Stmt.op 13 Op.add (Atom.var 11) (Atom.var 12),
    Stmt.store 1 (Atom.var 13) (Atom.var 14)])

/-- The inverse of the table in the array `2` is written to the factor at the place in the
variable `11`. -/
def appendFactor : Stmt :=
  forStrands (Stmt.block [
    Stmt.load 14 2 (Atom.var 12),
    Stmt.op 13 Op.add (Atom.var 11) (Atom.var 14),
    Stmt.store 1 (Atom.var 13) (Atom.var 12)])

/-- One step of the passage of the canonical factor with its inverse table in the array `2`
through the factors, at the factor with the place in the variable `11`. -/
def pairStep : Stmt :=
  Stmt.block [
    complementTable,
    labelCycles 6 3 (Atom.const 0),
    labelCycles 1 4 (Atom.var 11),
    meetTable,
    scatter 2 6 (Atom.const 0),
    scatter 1 2 (Atom.var 11),
    storeFactor]

/-- The canonical factor with its inverse table in the array `2` is pushed through the factors,
and what is left of it becomes a new last factor. -/
def push : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 5) (Stmt.block [
      Stmt.op 11 Op.mul (Atom.var 10) (Atom.var 0),
      pairStep,
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
    Stmt.op 11 Op.mul (Atom.var 5) (Atom.var 0),
    appendFactor,
    Stmt.op 5 Op.add (Atom.var 5) (Atom.const 1)]

/-- The letters are read from the right, and each is pushed through the factors. -/
def readWord : Stmt :=
  Stmt.block [
    Stmt.set 2 (Atom.const 0),
    Stmt.set 4 (Atom.const 0),
    Stmt.set 5 (Atom.const 0),
    Stmt.set 3 (Atom.var 1),
    Stmt.loop Cmp.gt (Atom.var 3) (Atom.const 0) (Stmt.block [
      Stmt.op 3 Op.sub (Atom.var 3) (Atom.const 1),
      decode,
      fillLetter,
      push])]

/-- A word for the factor at the place in the variable `11` is written to the output, behind the
next free place: the letters `(i, b i)` of the strands `i` with `b i < i`, for the table `b` of the
factor, in decreasing order of `i`. The variable `19` counts these letters. -/
def emitFactor : Stmt :=
  Stmt.block [
    Stmt.set 19 (Atom.const 0),
    Stmt.op 13 Op.add (Atom.var 20) (Atom.const 1),
    Stmt.set 12 (Atom.var 0),
    Stmt.loop Cmp.gt (Atom.var 12) (Atom.const 0) (Stmt.block [
      Stmt.op 12 Op.sub (Atom.var 12) (Atom.const 1),
      Stmt.op 14 Op.add (Atom.var 11) (Atom.var 12),
      Stmt.load 14 1 (Atom.var 14),
      Stmt.ite Cmp.lt (Atom.var 14) (Atom.var 12)
        (Stmt.block [
          Stmt.op 15 Op.add (Atom.var 12) (Atom.const 1),
          Stmt.store 8 (Atom.var 13) (Atom.var 15),
          Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
          Stmt.op 15 Op.add (Atom.var 14) (Atom.const 1),
          Stmt.store 8 (Atom.var 13) (Atom.var 15),
          Stmt.op 13 Op.add (Atom.var 13) (Atom.const 1),
          Stmt.op 19 Op.add (Atom.var 19) (Atom.const 1)])
        Stmt.skip])]

/-- The word of a factor is kept in the output, with its number of letters in front, unless the
factor is `1`, without letters, or `δ`, with `n - 1` letters; the latter adds one to the exponent
of `δ`. -/
def keepFactor : Stmt :=
  Stmt.ite Cmp.gt (Atom.var 19) (Atom.const 0)
    (Stmt.block [
      Stmt.op 14 Op.add (Atom.var 19) (Atom.const 1),
      Stmt.ite Cmp.eq (Atom.var 14) (Atom.var 0)
        (Stmt.op 2 Op.add (Atom.var 2) (Atom.const 1))
        (Stmt.block [
          Stmt.store 8 (Atom.var 20) (Atom.var 19),
          Stmt.set 20 (Atom.var 13),
          Stmt.op 21 Op.add (Atom.var 21) (Atom.const 1)])])
    Stmt.skip

/-- The left-canonical form is written to the array `8`: the exponent of `δ`, the number of
factors, and for each factor its number of letters and its letters. -/
def writeForm : Stmt :=
  Stmt.block [
    Stmt.set 20 (Atom.const 2),
    Stmt.set 21 (Atom.const 0),
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 5) (Stmt.block [
      Stmt.op 11 Op.mul (Atom.var 10) (Atom.var 0),
      emitFactor,
      keepFactor,
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
    Stmt.store 8 (Atom.const 0) (Atom.var 2),
    Stmt.store 8 (Atom.const 1) (Atom.var 21)]

/-- The whole program: from `n` in the variable `0`, the number of letters of two words in the
variable `1`, that of the first word in the variable `22` and the letters of both words in the
array `0`, to the left-canonical form of the product of the inverse of the first word and the
second word in the array `8`. -/
def main : Stmt :=
  Stmt.block [joinWords, readWord, writeForm]

end FurtherTheorems.BandWordProblem
