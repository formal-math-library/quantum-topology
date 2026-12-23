/-
Formulas in conjunctive normal form and the code operators of their counting networks.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# Code operators of a counting network

The hard half of the dichotomy for the Jones polynomial counts the satisfying assignments of a
formula in conjunctive normal form by a product of operators on the code space
`(Fin B → Bool) → K` of `B` blocks.  This file holds the definitions that the blocks of that
proof share: the formulas and their number of satisfying assignments, the matrices of the eight
kinds of code operators, and the network of a formula, a list of code operators written by a
program from the formula.

## Main definitions

* `JonesDichotomy.CNF`, `JonesDichotomy.numSat`: formulas in conjunctive normal form and the
  number of their satisfying assignments.
* `JonesDichotomy.CodeOp`, `JonesDichotomy.opMatrix`, `JonesDichotomy.netMatrix`: code operators,
  their matrices on `B` blocks, and the matrix of a list of them.
* `JonesDichotomy.cnfNet`: the network of a formula, with `JonesDichotomy.netScalar`, the monomial
  by which its entry at the zero word differs from the number of satisfying assignments.
-/

namespace JonesDichotomy

/-- A formula in conjunctive normal form: a list of clauses, each a list of literals, a literal
being a variable with a polarity (`true`: the variable, `false`: its negation). -/
abbrev CNF : Type := List (List (ℕ × Bool))

/-- The number of assignments of the variables `0, …, V - 1` that satisfy the formula. -/
def numSat (V : ℕ) (Φ : CNF) : ℕ :=
  (Finset.univ.filter fun σ : Fin V → Bool =>
    ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, σ ⟨l.1, h⟩ = l.2).card

variable {K : Type*} [Field K]

/-- The matrix of `p₂ = e₂ / δ` on the code of one block (row `s'`, column `s`):
`(1 / δ²) [[1, 1], [Δ₂, Δ₂]]`, `Δ₂ = δ² - 1`. -/
def mP (δ : K) (s' _s : Bool) : K := (if s' then δ ^ 2 - 1 else 1) / δ ^ 2

/-- The matrix of `q₂ = 1 - p₂` on the code of one block. -/
def mQ (δ : K) (s' s : Bool) : K := (if s' = s then 1 else 0) - mP δ s' s

/-- The matrix of `p₁` on the code of one block: the projection to the bit `false`. -/
def m0 (s' s : Bool) : K := if s' = false ∧ s = false then 1 else 0

/-- The matrix of `q₁ + ρ p₁` on the code of one block: the weight `ρ` on the bit `false`. -/
def mLam (ρ : K) (s' s : Bool) : K := if s' = s then (if s then 1 else ρ) else 0

/-- The matrix of `q₂ - Δ₂⁻¹ p₂` on the code of one block: `[[κ, -1/Δ₂], [-1, 0]]`. -/
def mNeg (δ : K) (s' s : Bool) : K := mQ δ s' s - (δ ^ 2 - 1)⁻¹ * mP δ s' s

/-- The weights of the equality operator of two blocks: `diag(1, 0, 0, 1/Δ₂) / δ⁴`. -/
def gE (δ : K) (a b : Bool) : K :=
  if a = b then (if a then (δ ^ 2 - 1)⁻¹ else 1) / δ ^ 4 else 0

/-- The weights of the disjunction operator of two blocks: `diag(0, 1, 1, κ) / δ⁴`,
`κ = 1 - 1/Δ₂`. -/
def gO (δ : K) (a b : Bool) : K :=
  if a || b then (if a && b then 1 - (δ ^ 2 - 1)⁻¹ else 1) / δ ^ 4 else 0

/-- A matrix of one block placed on the block `b` of `B` blocks (the identity when `B ≤ b`). -/
def placeOne (B b : ℕ) (M : Bool → Bool → K) : Matrix (Fin B → Bool) (Fin B → Bool) K :=
  fun s' s => if hb : b < B then
      (if ∀ j : Fin B, (j : ℕ) ≠ b → s' j = s j then M (s' ⟨b, hb⟩) (s ⟨b, hb⟩) else 0)
    else (1 : Matrix (Fin B → Bool) (Fin B → Bool) K) s' s

/-- A weight of two bits as a diagonal matrix on the blocks `a`, `b` of `B` blocks. -/
def placeDiag (B a b : ℕ) (G : Bool → Bool → K) : Matrix (Fin B → Bool) (Fin B → Bool) K :=
  Matrix.diagonal fun s => if h : a < B ∧ b < B then G (s ⟨a, h.1⟩) (s ⟨b, h.2⟩) else 1

/-- A code operator: its kind and its blocks. Kinds: `0` `p₂`, `1` `q₂`, `2` `p₁`,
`3` weight `Δ₂` on `false`, `4` weight `κ` on `false`, `5` `q₂ - Δ₂⁻¹ p₂` (these on the first
block); `6` equality, `7` disjunction (on both blocks). -/
abbrev CodeOp : Type := Fin 8 × ℕ × ℕ

/-- The matrix of a code operator on `B` blocks. -/
def opMatrix (δ : K) (B : ℕ) (op : CodeOp) : Matrix (Fin B → Bool) (Fin B → Bool) K :=
  (![placeOne B op.2.1 (mP δ), placeOne B op.2.1 (mQ δ), placeOne B op.2.1 m0,
    placeOne B op.2.1 (mLam (δ ^ 2 - 1)), placeOne B op.2.1 (mLam (1 - (δ ^ 2 - 1)⁻¹)),
    placeOne B op.2.1 (mNeg δ), placeDiag B op.2.1 op.2.2 (gE δ),
    placeDiag B op.2.1 op.2.2 (gO δ)] : Fin 8 → Matrix (Fin B → Bool) (Fin B → Bool) K) op.1

/-- The matrix of a list of code operators: the first operator of the list acts first. -/
def netMatrix (δ : K) (B : ℕ) (ops : List CodeOp) : Matrix (Fin B → Bool) (Fin B → Bool) K :=
  (ops.reverse.map (opMatrix δ B)).prod

/-- The operators that make the blocks of the variables: `p₂`, then the weight `Δ₂`. -/
def rootOps (V : ℕ) : List CodeOp :=
  (List.range V).flatMap fun v => [(0, v, 0), (3, v, 0)]

/-- The operators of the occurrence number `o` of a literal `l`: a copy of the variable on the
block `V + 2 o`, and for a positive literal its negation there (with a second copy on the block
`V + 2 o + 1`, which is then closed). -/
def occOps (V o : ℕ) (l : ℕ × Bool) : List CodeOp :=
  [(0, V + 2 * o, 0), (6, l.1, V + 2 * o)] ++
    if l.2 then [(0, V + 2 * o + 1, 0), (6, V + 2 * o, V + 2 * o + 1), (5, V + 2 * o, 0),
      (7, V + 2 * o + 1, V + 2 * o), (3, V + 2 * o, 0), (0, V + 2 * o + 1, 0),
      (2, V + 2 * o + 1, 0)]
    else []

/-- The operators that close blocks: `p₂`, then `p₁`. -/
def discardOps (bs : List ℕ) : List CodeOp :=
  bs.flatMap fun b => [(0, b, 0), (2, b, 0)]

/-- The operators of a clause with the hidden block `h` and the blocks `rails` of its literals:
`q₂` on the hidden block, a disjunction and two weights `κ` for each literal, then all closed. -/
def clauseOps (h : ℕ) (rails : List ℕ) : List CodeOp :=
  [(1, h, 0)] ++ rails.flatMap (fun r => [(7, h, r), (4, h, 0), (4, r, 0)]) ++
    discardOps (h :: rails)

/-- The blocks of the literals of the clauses, the first occurrence having the number `o`. -/
def clauseRails (V : ℕ) : ℕ → CNF → List (List ℕ)
  | _, [] => []
  | o, c :: Φ => (List.range c.length).map (fun j => V + 2 * (o + j)) ::
      clauseRails V (o + c.length) Φ

/-- The network of a formula with `V` variables: the number of blocks and the operators. Blocks:
`v < V` for the variables, `V + 2 o` and `V + 2 o + 1` for the occurrence `o`, then one hidden
block for each clause. -/
def cnfNet (V : ℕ) (Φ : CNF) : ℕ × List CodeOp :=
  (V + 2 * Φ.flatten.length + Φ.length,
    rootOps V ++ (Φ.flatten.zipIdx.flatMap fun p => occOps V p.2 p.1) ++
      discardOps (List.range V) ++
      (clauseRails V 0 Φ).zipIdx.flatMap fun p =>
        clauseOps (V + 2 * Φ.flatten.length + p.2) p.1)

/-- The monomial of the network of a formula: with `P`, `N` the numbers of positive and negative
occurrences, `L = P + N` and `C` the number of clauses,
`(-1) ^ (P + C) Δ₂ ^ (V + C) κ ^ L δ ^ (-(4 V + 8 N + 20 P + 4 L + 4 C))`. -/
def netScalar (δ : K) (V : ℕ) (Φ : CNF) : K :=
  (-1) ^ ((Φ.flatten.filter fun l => l.2).length + Φ.length) *
    (δ ^ 2 - 1) ^ (V + Φ.length) * (1 - (δ ^ 2 - 1)⁻¹) ^ Φ.flatten.length *
    δ⁻¹ ^ (4 * V + 8 * (Φ.flatten.filter fun l => !l.2).length +
      20 * (Φ.flatten.filter fun l => l.2).length + 4 * Φ.flatten.length + 4 * Φ.length)

end JonesDichotomy
