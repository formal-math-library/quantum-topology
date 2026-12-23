import Canon.Lemmas.JonesDichotomy.CodeOps
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Site words

A site word is a list of sites on the strands of a register of blocks of four strands: swaps of
two neighbouring blocks, twist regions with a variable, and the inverse full twist of the first
four strands with a variable. At a point `k`, which gives a number to each of the four
variables, a site word is a braid word, written by its letters as numbers: a twist region of the
variable `v` has `2 * k v` letters and the full twist `k v` turns. The code operators of
`Canon/Lemmas/JonesDichotomy/CodeOps.lean` are site words: an operator of one block is one twist
region, an equality or a disjunction of two blocks is the gadget of the first two blocks between
the swaps that bring the two blocks there and back.

## Main definitions

* `JonesDichotomy.Site`, `JonesDichotomy.siteNat`, `JonesDichotomy.realNat`: sites and the braid
  word of a site word at a point.
* `JonesDichotomy.swapCount`, `JonesDichotomy.turnCount`, `JonesDichotomy.siteDeg`: the numbers
  of swaps and of turns, and the number of sites of a variable weighted by their degree.
* `JonesDichotomy.opSites`, `JonesDichotomy.netSites`: the site word of a code operator and of a
  list of code operators.
* `JonesDichotomy.targets`: the point at which the sites of a network are its operators.
-/

namespace JonesDichotomy

/-- A site of a site word: its kind, its position, its sign and its variable. Kind `0`: the swap
of the blocks `position` and `position + 1` (sixteen positive letters; sign and variable are not
read). Kind `1`: a twist region at the generator `position`, of the sign `sign`, with twice as
many letters as the value of the variable. Kind `2`: the inverse full twist of the first four
strands, with as many turns as the value of the variable (position and sign are not read). -/
abbrev Site : Type := Fin 3 × ℕ × Bool × Fin 4

/-- The braid word, letters as numbers, that lets the four strands of the block `b` pass the four
strands of the block `b + 1`: sixteen positive letters. -/
def swapNat (b : ℕ) : List (ℕ × Bool) :=
  [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3].map fun i => (4 * b + i, true)

/-- The inverse full twist of the first four strands, letters as numbers: the twelve negative
letters of the product of the Jucys–Murphy words `σ₀²`, `σ₁ σ₀² σ₁`, `σ₂ σ₁ σ₀² σ₁ σ₂`. -/
def fullTwistInvNat : List (ℕ × Bool) :=
  [0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2].map fun i => (i, false)

/-- The braid word of a site at the point `k`, letters as numbers. -/
def siteNat (k : Fin 4 → ℕ) (s : Site) : List (ℕ × Bool) :=
  (![swapNat s.2.1, List.replicate (2 * k s.2.2.2) (s.2.1, s.2.2.1),
    (List.replicate (k s.2.2.2) fullTwistInvNat).flatten] : Fin 3 → List (ℕ × Bool)) s.1

/-- The braid word of a site word at the point `k`, letters as numbers. -/
def realNat (k : Fin 4 → ℕ) (W : List Site) : List (ℕ × Bool) :=
  W.flatMap (siteNat k)

/-- The number of block swaps of a site word. -/
def swapCount (W : List Site) : ℕ :=
  W.countP fun s => s.1 = 0

/-- The number of turns of the full twists of a site word at the point `k`. -/
def turnCount (k : Fin 4 → ℕ) (W : List Site) : ℕ :=
  ((W.filter fun s => s.1 = 2).map fun s => k s.2.2.2).sum

/-- The bound of the degree in the variable `v` of the polynomials of a site word: one for each
twist region and three for each full twist with that variable. -/
def siteDeg (v : Fin 4) (W : List Site) : ℕ :=
  (W.map fun s => if s.2.2.2 = v then (![0, 1, 3] : Fin 3 → ℕ) s.1 else 0).sum

/-- The block swaps, in the order of time, that bring the blocks `a` and `b` of `B` blocks to
the places `0` and `1`: the swaps `a - 1, …, 0`, then `b' - 1, …, 1` for the place `b'` of the
block `b` after the first swaps. -/
def routeSwaps (B a b : ℕ) : List ℕ :=
  ((List.range B).filter fun t => t < a).reverse ++
    ((List.range B).filter fun t => 0 < t ∧ t < (if b < a then b + 1 else b)).reverse

/-- The sites of the gadget of the first two blocks, the first site leftmost in the product:
the full twist, then twist regions at the generators `3`, `2`, `4`, `3`, all with the variable
`0`; the region at the generator `4` is positive for the disjunction (`o = true`) and negative
for the equality. -/
def gadgetSites (o : Bool) : List Site :=
  [(2, 0, false, 0), (1, 3, false, 0), (1, 2, false, 0), (1, 4, o, 0), (1, 3, false, 0)]

/-- The site word of a code operator on `B` blocks, the first site leftmost in the product: one
twist region for an operator of one block, and for an equality or a disjunction the gadget of
the first two blocks between the swaps of `routeSwaps` and the same swaps in the opposite
order. -/
def opSites (B : ℕ) (op : CodeOp) : List Site :=
  (![[(1, 4 * op.2.1 + 1, false, 0)], [(1, 4 * op.2.1 + 1, true, 0)],
    [(1, 4 * op.2.1, false, 0)], [(1, 4 * op.2.1, true, 1)], [(1, 4 * op.2.1, true, 2)],
    [(1, 4 * op.2.1 + 1, true, 3)],
    (routeSwaps B op.2.1 op.2.2).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites false ++
      ((routeSwaps B op.2.1 op.2.2).map fun t => ((0, t, true, 0) : Site)).reverse,
    (routeSwaps B op.2.1 op.2.2).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites true ++
      ((routeSwaps B op.2.1 op.2.2).map fun t => ((0, t, true, 0) : Site)).reverse] :
    Fin 8 → List Site) op.1

/-- The site word of a list of code operators on `B` blocks. The first operator of the list
acts first, so its sites stand last. -/
def netSites (B : ℕ) (ops : List CodeOp) : List Site :=
  ops.reverse.flatMap (opSites B)

/-- The point at which the sites of a network are its operators, for the loop value `δ`: the
variables take the values `0`, `δ² - 1`, `1 - 1 / (δ² - 1)` and `-1 / (δ² - 1)`. -/
def targets {K : Type*} [Field K] (δ : K) : Fin 4 → K :=
  ![0, δ ^ 2 - 1, 1 - (δ ^ 2 - 1)⁻¹, -(δ ^ 2 - 1)⁻¹]

end JonesDichotomy
