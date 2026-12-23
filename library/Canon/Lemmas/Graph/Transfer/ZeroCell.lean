import Canon.Lemmas.Graph.Transfer.NetworkWord
import Mathlib.Tactic.FinCases

/-!
# The cell words of the counting network at `q = 0`

The table of words on the cell `t b t b t` that writes the code operators of the counting
network (`JonesDichotomy.opMatrix` at the loop value `2`) in the model of the connected
spanning sets of edges: the letter `(false, p, c)` is the operator `1 + x J(p, p + 1)` and the
letter `(true, p, c)` the operator `1 + x D(p)`, with `x` the weight of the class `c`, `J` the
join of two sites and `D` the removal of a site from its block.

* `Graph.Transfer.zeroWeight`, `Graph.Transfer.zeroPair`: the fourteen weights of the classes,
  and the pairs of weights of presence and absence of the edges of the classes.
* `Graph.Transfer.hopWord`, `Graph.Transfer.joinWord`, `Graph.Transfer.diagWord`: the hop, the
  conditional join and the diagonal word, from which the words of two bits are made.
* `Graph.Transfer.zeroCell`: the table of the nine cell words.
* `Graph.Transfer.zeroFactor`: the factors of the words of the code operators.
-/

namespace Graph.Transfer

/-- The weights of the classes of the letters at `q = 0`: the letter `(false, p, c)` is the
operator `1 + x J(p, p + 1)` and the letter `(true, p, c)` the operator `1 + x D(p)`, with `x`
the weight of the class `c`. The classes `0, …, 7` are those of the edges between two sites,
the classes `8, …, 13` those of the new vertices. -/
def zeroWeight (K : Type*) [Field K] : Fin 14 → K :=
  ![-2, -7 / 4, -4 / 3, -1, -1 / 2, -1 / 3, 1, 2, -1, -1 / 2, 1 / 7, 1 / 2, 1, 3 / 2]

/-- The weights of the classes at `q = 0` are not zero. -/
theorem zeroWeight_ne_zero (K : Type*) [Field K] [CharZero K] (c : Fin 14) :
    zeroWeight K c ≠ 0 := by
  fin_cases c <;> simp [zeroWeight]

/-- The pair of weights of a class at `q = 0`, for the presence and for the absence of an edge
of the class: an edge between two sites has the weight of its class when present and `1` when
absent, the edge of a new vertex the weight `1` when present and the weight of its class when
absent. -/
def zeroPair (K : Type*) [Field K] (c : Fin 14) : K × K :=
  if (c : ℕ) < 8 then (zeroWeight K c, 1) else (1, zeroWeight K c)

/-- The two weights of a class at `q = 0` are not zero. -/
theorem zeroPair_ne_zero (K : Type*) [Field K] [CharZero K] (c : Fin 14) :
    (zeroPair K c).1 ≠ 0 ∧ (zeroPair K c).2 ≠ 0 := by
  unfold zeroPair
  split_ifs
  · exact ⟨zeroWeight_ne_zero K c, one_ne_zero⟩
  · exact ⟨one_ne_zero, zeroWeight_ne_zero K c⟩

/-- The hop: the bit of the site `x` goes to the neighbouring site `y`, and the site `x` becomes
a tooth. The first letter of the list acts first. -/
def hopWord (x y : ℕ) : List RawLetter :=
  [(true, y, 8), (false, min x y, 6), (true, x, 8), (true, y, 12), (false, min x y, 4),
    (true, x, 12)]

/-- The conditional join of the site `a` with its neighbour `c`, with the class `k` on the edge
between them, controlled by the other neighbour `b` of `a`. -/
def joinWord (c a b k : ℕ) : List RawLetter :=
  [(false, min a b, 6), (true, a, 8), (false, min c a, k), (true, a, 12), (false, min a b, 4)]

/-- The diagonal word of the neighbouring sites `u₁`, `u₂` with the tooth `c` on the other side
of `u₁`: the classes `k₁`, then `k₂`, on the two edges between `u₁` and `u₂`, the class `k` on
the edge between `c` and `u₁`, and the class `d` on the two new vertices over `u₁`. -/
def diagWord (c u₁ u₂ k₁ d k k₂ : ℕ) : List RawLetter :=
  [(false, min u₁ u₂, k₁), (true, u₁, d), (false, min c u₁, k), (true, u₁, d),
    (false, min u₁ u₂, k₂)]

/-- The table of the cell words at `q = 0`, on the cell `t b t b t` of five sites `0, …, 4`,
the first letter acting first: for `k < 6` the word of the operator of kind `k` on the bit of
the site `1` beside the tooth `0`; for `k = 6`, `7` the word of the equality and of the
disjunction of the bits of the sites `1` and `3`; for `k = 8` the word that exchanges these two
bits. -/
def zeroCell : Fin 9 → List RawLetter :=
  ![[(true, 1, 11), (false, 0, 3), (true, 1, 9)], [(true, 1, 13), (false, 0, 3), (true, 1, 11)],
    [(true, 1, 12), (false, 0, 3), (true, 1, 12)], [(false, 0, 7)], [(false, 0, 5)],
    [(true, 1, 12), (false, 0, 2)],
    hopWord 1 2 ++ diagWord 4 3 2 6 12 3 4 ++ diagWord 1 2 3 6 12 3 4 ++ [(false, 1, 7)] ++
      hopWord 2 1,
    hopWord 1 2 ++ diagWord 1 2 3 3 10 1 0 ++ [(false, 1, 1)] ++ hopWord 2 1,
    hopWord 1 2 ++ ([(true, 3, 9)] ++ joinWord 1 2 3 0 ++ [(true, 3, 11)]) ++
      ([(true, 2, 9)] ++ joinWord 4 3 2 0 ++ [(true, 2, 11)]) ++
      ([(true, 3, 9)] ++ joinWord 1 2 3 0 ++ [(true, 3, 11)]) ++ hopWord 2 1]

/-- The letters of the cell words of one bit at `q = 0` lie at the sites `0` and `1`. -/
theorem zeroCell_fst_le_one : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ zeroCell k, l.2.1 ≤ 1 := by
  decide

/-- The letters of the cell words at `q = 0` lie before the last tooth of the cell. -/
theorem zeroCell_fst_le_three : ∀ k : Fin 9, ∀ l ∈ zeroCell k, l.2.1 ≤ 3 := by
  decide

/-- The classes of the letters of the cell words at `q = 0` are below `14`. -/
theorem zeroCell_snd_lt : ∀ k : Fin 9, ∀ l ∈ zeroCell k, l.2.2 < 14 := by
  decide

/-- No letter of the cell words at `q = 0` makes a new vertex over the first tooth of the
cell. -/
theorem zeroCell_one_le_fst : ∀ k : Fin 9, ∀ l ∈ zeroCell k, l.1 = true → 1 ≤ l.2.1 := by
  decide

/-- The factors of the words of the code operators at `q = 0`: the word of an operator of the
kind `k` acts on the code as this factor times the matrix of the operator at the loop
value `2`. -/
def zeroFactor (K : Type*) [Field K] : Fin 8 → K :=
  ![1, -1, -1, 1, 1, -1, 48, 12]

/-- The factors of the words at `q = 0` are not zero. -/
theorem zeroFactor_ne_zero (K : Type*) [Field K] [CharZero K] (k : Fin 8) :
    zeroFactor K k ≠ 0 := by
  fin_cases k <;> simp [zeroFactor]

end Graph.Transfer
