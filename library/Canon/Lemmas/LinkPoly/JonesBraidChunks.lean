/-
The list of coefficients of the broken trace of a braid word on eight strands as a sum of eight
partial sums, each small enough for the kernel.
-/
import Canon.Lemmas.LinkPoly.JonesBraidEval

/-!
# The broken trace of a braid word in parts

The list `Braid.JonesEval.coeffs m w` is a sum over the `2 ^ (m - 1)` basis vectors whose first
tensor factor is `e₀`.  The kernel computes it for a word on eight strands in less than a minute,
but with several gigabytes of memory.  This file cuts the sum into partial sums over the basis
vectors with given first tensor factors, which the kernel computes one at a time.

## Main definitions

* `Braid.JonesEval.chunk m w p k`: the sum of the contributions of the basis vectors whose list
  of tensor factors is `p` followed by a list of length `k`.

## Main results

* `Braid.JonesEval.chunk_succ`: a partial sum is the sum of the two partial sums with one more
  given tensor factor.
* `Braid.JonesEval.coeffs_eight_eq`: for a word on eight strands, the list of coefficients is
  the sum of the eight partial sums with four given tensor factors, the first being `e₀`.
-/

namespace Braid

namespace JonesEval

/-- The sum of lists of coefficients is associative. -/
theorem padd_assoc (p q r : List ℤ) : padd (padd p q) r = padd p (padd q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      cases r with
      | nil => rfl
      | cons c r => simp only [padd, ih, add_assoc]

/-- The sum of the lists of a concatenation is the sum of the two sums. -/
theorem foldr_padd_append (L₁ L₂ : List (List ℤ)) :
    (L₁ ++ L₂).foldr padd [] = padd (L₁.foldr padd []) (L₂.foldr padd []) := by
  induction L₁ with
  | nil => rfl
  | cons p L₁ ih => simp only [List.cons_append, List.foldr_cons, ih, padd_assoc]

/-- The sum of the contributions to the broken trace of a word on `m` strands of the basis
vectors whose list of tensor factors is `p` followed by a list of length `k`. -/
def chunk (m : ℕ) (w : List (ℕ × Bool)) (p : List Bool) (k : ℕ) : List ℤ :=
  ((paths k).map fun l => diag m w (p ++ l)).foldr padd []

/-- A partial sum is the sum of the two partial sums with one more given tensor factor. -/
theorem chunk_succ (m : ℕ) (w : List (ℕ × Bool)) (p : List Bool) (k : ℕ) :
    chunk m w p (k + 1) = padd (chunk m w (p ++ [false]) k) (chunk m w (p ++ [true]) k) := by
  simp only [chunk, paths, List.map_append, List.map_map, foldr_padd_append, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]

/-- For a word on eight strands, the list of coefficients is the sum of the eight partial sums
with four given tensor factors, the first being `e₀`. -/
theorem coeffs_eight_eq (w : List (ℕ × Bool)) :
    coeffs 8 w =
      padd
        (padd
          (padd (chunk 8 w [false, false, false, false] 4)
            (chunk 8 w [false, false, false, true] 4))
          (padd (chunk 8 w [false, false, true, false] 4)
            (chunk 8 w [false, false, true, true] 4)))
        (padd
          (padd (chunk 8 w [false, true, false, false] 4)
            (chunk 8 w [false, true, false, true] 4))
          (padd (chunk 8 w [false, true, true, false] 4)
            (chunk 8 w [false, true, true, true] 4))) :=
  calc coeffs 8 w = chunk 8 w [false] (6 + 1) := rfl
    _ = padd (chunk 8 w [false, false] (5 + 1)) (chunk 8 w [false, true] (5 + 1)) :=
      chunk_succ 8 w [false] 6
    _ = padd
          (padd (chunk 8 w [false, false, false] (4 + 1)) (chunk 8 w [false, false, true] (4 + 1)))
          (padd (chunk 8 w [false, true, false] (4 + 1)) (chunk 8 w [false, true, true] (4 + 1))) :=
      congrArg₂ padd (chunk_succ 8 w [false, false] 5) (chunk_succ 8 w [false, true] 5)
    _ = _ :=
      congrArg₂ padd
        (congrArg₂ padd (chunk_succ 8 w [false, false, false] 4)
          (chunk_succ 8 w [false, false, true] 4))
        (congrArg₂ padd (chunk_succ 8 w [false, true, false] 4)
          (chunk_succ 8 w [false, true, true] 4))

end JonesEval

end Braid
