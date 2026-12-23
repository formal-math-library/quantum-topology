import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# The models of the graphs of norm at most two

Adjacency numbers on natural numbers for the paths, the forks, the exceptional trees, their
extended forms and the cycles, together with the relation of having the same adjacency numbers
up to a bijection of the vertices.

* `Finite`: `pathAdj` on `Fin n` is `A_n`, `forkAdj` on `Fin n` is `D_n` (`4 ≤ n`), and
  `twigAdj 2 (n - 1)` on `Fin n` is `E_n` (`n = 6, 7, 8`).
* `Extended`: `cycleAdj n` on `Fin (n + 1)` is `Ã_n`, `forkTwoAdj n` on `Fin (n + 1)` is `D̃_n`,
  `tripodAdj` on `Fin 7` is `Ẽ₆`, `twigAdj 3 7` on `Fin 8` is `Ẽ₇`, `twigAdj 2 8` on `Fin 9` is
  `Ẽ₈`.
* `Infinite`: `pathAdj` on `ℕ` is `A_∞`, `intPathAdj` on `ℤ` is `A_{∞,∞}`, `forkAdj` on `ℕ`
  is `D_∞`.
-/

namespace SmallNormGraph

/-- The path on natural numbers: `i` and `i + 1` are joined. -/
def pathAdj (i j : ℕ) : ℕ :=
  if i + 1 = j ∨ j + 1 = i then 1 else 0

/-- The two-sided path on the integers: `i` and `i + 1` are joined. -/
def intPathAdj (i j : ℤ) : ℕ :=
  if i + 1 = j ∨ j + 1 = i then 1 else 0

/-- The fork: a path on the positive numbers and the extra vertex `0`, which is joined to `2`. -/
def forkAdj (i j : ℕ) : ℕ :=
  if (i + 1 = j ∧ 1 ≤ i) ∨ (j + 1 = i ∧ 1 ≤ j) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- The twig: a path on the numbers below `m` and the vertex `m`, which is joined to `k`. -/
def twigAdj (k m i j : ℕ) : ℕ :=
  if (i + 1 = j ∧ j < m) ∨ (j + 1 = i ∧ i < m) ∨ (i = k ∧ j = m) ∨ (i = m ∧ j = k) then 1 else 0

/-- The path on `0, …, n - 1` forked at both ends: the fork on these numbers and the vertex `n`,
which is joined to `n - 2`. -/
def forkTwoAdj (n i j : ℕ) : ℕ :=
  if i < n ∧ j < n then forkAdj i j
  else if (i + 2 = n ∧ j = n) ∨ (j + 2 = n ∧ i = n) then 1 else 0

/-- The tripod with three arms of two edges: the path on `0, …, 4`, and `2`, `5`, `6` in a
row. -/
def tripodAdj (i j : ℕ) : ℕ :=
  if (i + 1 = j ∧ j < 5) ∨ (j + 1 = i ∧ i < 5) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1 else 0

/-- The cycle on the numbers up to `n`: `i` and its successor modulo `n + 1` are joined; for
`n = 1` there are two edges. -/
def cycleAdj (n i j : ℕ) : ℕ :=
  (if (i + 1) % (n + 1) = j then 1 else 0) + if (j + 1) % (n + 1) = i then 1 else 0

/-- The adjacency numbers `B` are those of `A` up to a bijection of the vertices. -/
def Iso {V W : Type*} (A : V → V → ℕ) (B : W → W → ℕ) : Prop :=
  ∃ e : W ≃ V, ∀ a b, A (e a) (e b) = B a b

/-- The restriction of adjacency numbers on natural numbers to the numbers below `n`. -/
def onFin (B : ℕ → ℕ → ℕ) (n : ℕ) : Fin n → Fin n → ℕ := fun i j => B i j

variable {V : Type*} (A : V → V → ℕ)

/-- The graph is one of `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`, `E₇`, `E₈`. -/
def Finite : Prop :=
  (∃ n, 1 ≤ n ∧ Iso A (onFin pathAdj n)) ∨ (∃ n, 4 ≤ n ∧ Iso A (onFin forkAdj n)) ∨
    Iso A (onFin (twigAdj 2 5) 6) ∨ Iso A (onFin (twigAdj 2 6) 7) ∨
      Iso A (onFin (twigAdj 2 7) 8)

/-- The graph is one of `Ã_n` (`n ≥ 1`), `D̃_n` (`n ≥ 4`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈`. -/
def Extended : Prop :=
  (∃ n, 1 ≤ n ∧ Iso A (onFin (cycleAdj n) (n + 1))) ∨
    (∃ n, 4 ≤ n ∧ Iso A (onFin (forkTwoAdj n) (n + 1))) ∨
    Iso A (onFin tripodAdj 7) ∨ Iso A (onFin (twigAdj 3 7) 8) ∨ Iso A (onFin (twigAdj 2 8) 9)

/-- The graph is one of `A_∞`, `A_{∞,∞}`, `D_∞`. -/
def Infinite : Prop :=
  Iso A pathAdj ∨ Iso A intPathAdj ∨ Iso A forkAdj

/-- The simple graph in which two different vertices are joined when some edge joins them. -/
def support : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => A v w ≠ 0

end SmallNormGraph
