/-
Moves II and III on wirings in strand form: the statements.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# Moves II and III on wirings in strand form

The moves of type II and III on the wiring of a tangle diagram come down, by locality, to
statements about small wirings whose variables are the segments of two or three strands.  This
file states them as properties of `n`, so that the files that use them depend on the statements
only.

In a code `PieceCode.crossing s i₁ i₂ i₃ i₄` both strands point upwards: `i₁` is the upper left
and `i₂` the upper right variable (outgoing), `i₃` the lower right and `i₄` the lower left
variable (incoming); the strands run from `i₄` to `i₂` and from `i₃` to `i₁`, and for `s = true`
the strand from `i₄` to `i₂` passes behind.

* `KhovanovRozansky.strandPotential n k`: the potential of `k` strands.
* `KhovanovRozansky.WiringBigonParallel n`: move II for two strands with the same direction.
* `KhovanovRozansky.WiringBigonAntiparallel n`: move II for two strands with opposite directions.
* `KhovanovRozansky.WiringBraidMixed n`: move III for three strands with the same direction that
  lie in three layers.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- The potential `∑ (x_{k+i}ⁿ⁺¹ - x_iⁿ⁺¹)` of `k` strands that enter at the variables
`0, …, k - 1` and leave at the variables `k, …, 2k - 1`. -/
noncomputable def strandPotential (n k : ℕ) : MvPolynomial (Fin (k + k)) ℚ :=
  ∑ i : Fin k,
    (MvPolynomial.X (Fin.natAdd k i) ^ (n + 1) - MvPolynomial.X (Fin.castAdd k i) ^ (n + 1))

/-- Move II on wirings for `sl(n)`, two strands with the same direction.  The strands run
upwards, entering at `0` (left) and `1` (right) and leaving at `2` (left) and `3` (right); they
cross twice, with the signs `s` and `!s`, the variables between the two crossings being `4`
(left) and `5` (right).  Over the four ends the complex is that of the two arcs from `0` to `2`
and from `1` to `3`. -/
def WiringBigonParallel (n : ℕ) : Prop :=
  ∀ s : Bool, ComplexEquiv
    (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 5 1 0, .crossing (!s) 2 3 5 4]
      (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2))
    (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2))

/-- Move II on wirings for `sl(n)`, two strands with opposite directions.  The left strand runs
upwards from `0` to `2`, the right strand downwards from `1` to `3`; they cross twice, with the
signs `s` (lower crossing) and `!s` (upper crossing); between the crossings the left strand
carries the variable `4` and the right strand the variable `5`.  Over the four ends the complex
is that of the two arcs from `0` to `2` and from `1` to `3`. -/
def WiringBigonAntiparallel (n : ℕ) : Prop :=
  ∀ s : Bool, ComplexEquiv
    (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 3 0 5, .crossing (!s) 5 2 1 4]
      (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2))
    (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2))

/-- Move III on wirings for `sl(n)`, three strands with the same direction in three layers.  The
strands run upwards, entering at `0`, `1`, `2` and leaving at `3`, `4`, `5` (from left to right).
On the left side the strands in the positions `(1, 2)`, `(2, 3)`, `(1, 2)` cross, from bottom to
top, with the signs `s₁`, `s₂`, `s₃`; on the right side those in the positions `(2, 3)`, `(1, 2)`,
`(2, 3)`, with the signs `s₃`, `s₂`, `s₁`, so that each pair of strands keeps the sign of its
crossing; the inner variables are `6`, `7`, `8`.  The signs do not alternate: this is the
condition that the three strands lie in three layers.  Over the six ends the two complexes are
equivalent. -/
def WiringBraidMixed (n : ℕ) : Prop :=
  ∀ s₁ s₂ s₃ : Bool, ¬ (s₁ ≠ s₂ ∧ s₂ ≠ s₃) → ComplexEquiv
    (wiringComplex n
      [PieceCode.crossing s₁ (6 : Fin 9) 7 1 0, .crossing s₂ 8 5 2 7, .crossing s₃ 3 4 8 6]
      (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))
    (wiringComplex n
      [PieceCode.crossing s₃ (6 : Fin 9) 7 2 1, .crossing s₂ 3 8 6 0, .crossing s₁ 4 5 7 8]
      (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))

end KhovanovRozansky
