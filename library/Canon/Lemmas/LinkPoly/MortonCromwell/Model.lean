import Canon.Lemmas.LinkPoly.MortonCromwell.Compute
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.Basis

/-!
# The data of the computation

The words of the crossing of two cables of three strands, of the full twist against the writhe and
of the pieces of the two braids, the change of basis with its colours, and the weights, as they
enter the checks by the kernel.
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The word of the crossing of two cables of three strands. -/
def cableLetters : List (Fin (6 - 1) × Bool) :=
  [(2, true), (3, true), (4, true), (1, true), (2, true), (3, true), (0, true), (1, true),
    (2, true)]

/-- The word of the inverse crossing. -/
def cableLettersInv : List (Fin (6 - 1) × Bool) :=
  [(2, false), (1, false), (0, false), (3, false), (2, false), (1, false), (4, false), (3, false),
    (2, false)]

/-- The inverse full twist of three strands, which takes away a framing `1`. -/
def twistLetters : List (Fin (3 - 1) × Bool) :=
  [(1, false), (0, false), (1, false), (0, false), (1, false), (0, false)]

/-- The word before the piece that touches the last strand. -/
def headWord : List (Fin (3 - 1) × Bool) := [(0, true), (0, true)]

/-- The piece on the last three strands that the mutation turns over. -/
def middleWord : List (Fin (3 - 1) × Bool) :=
  [(1, false), (1, false), (0, true), (0, true), (1, false)]

/-- The word after the piece. -/
def tailWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false)]

/-- The columns of the change of basis to colours. -/
noncomputable def basisCol (j : ℕ) : List (ℕ × ℕ) := tableCol Tables.basis 8 j

/-- The columns of the inverse change of basis. -/
noncomputable def dualCol (j : ℕ) : List (ℕ × ℕ) := tableCol Tables.dual 8 j

/-- The weights of the four letters: `2 ^ (3 - 2 i)` modulo `101`. -/
def letterWeight (i : ℕ) : ℕ := [8, 2, 51, 38].getD i 0

/-- The weight of three letters. -/
def tripleWeight (k : ℕ) : ℕ :=
  letterWeight (k % 4) * letterWeight (k / 4 % 4) * letterWeight (k / 16 % 4) % 101

/-- The weight of a vector of the basis of colours. -/
def colourWeight (j : ℕ) : ℕ := Tables.weight.getD j 0

/-- The colour of a vector of the basis: the two copies of the hook, the symmetric and the
antisymmetric colour. -/
def colourIndex (j : ℕ) : ℕ :=
  bif Nat.blt j 20 then 0 else bif Nat.blt j 40 then 1 else bif Nat.blt j 60 then 2 else 3

/-- The scalar of the inverse full twist on each colour. -/
def twistScalar (j : ℕ) : ℕ := [1, 1, 30, 64].getD (colourIndex j) 0

/-- The six words on three strands in the order of `Tables.colourPoly`. -/
def shortWords : List (List (Fin (3 - 1) × Bool)) :=
  [[], [(0, true)], [(1, true)], [(0, true), (1, true)], [(1, true), (0, true)],
    [(0, true), (1, true), (0, true)]]

/-- The combination of the six words applied to a vector. -/
noncomputable def colourPolyCol (v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.zip shortWords Tables.colourPoly).flatMap fun wc =>
    (wordCol 4 6 crossCol crossInvCol wc.1 v).map fun e => (e.1, wc.2 * e.2 % 101)

end LinkPoly.MortonCromwell
