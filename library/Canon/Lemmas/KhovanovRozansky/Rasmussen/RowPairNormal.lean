/-
The Koszul pairs of Rasmussen's cube of resolutions against the Koszul factorizations of rank
one of the normal form of the level wiring.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.Lemmas.KhovanovRozansky.Rasmussen.WritheSums

/-!
# The Koszul pairs of the cube of resolutions and the pieces of the normal form

The normal form of the level wiring of the closed braid of a word `w` is a tensor product of
complexes of two Koszul factorizations of rank one, one for each letter (`rowPiece n w j`), and
of Koszul factorizations of rank one of the marks that are not second marks of letters.  The
vertices `t` of the cube of these complexes correspond to the resolutions `vertexRes w t` of the
crossings.  This file compares, vertex by vertex, the data of the normal form with the data of
Rasmussen's cube of resolutions: the Koszul pairs, the element `x₄ - x₂` of a crossing, the
grading shifts, the cohomological degrees and the signs of the edges.

## Main results

* `KhovanovRozansky.Rasmussen.rowPair_secondMark_eq_row`: the Koszul pair at the second mark of
  a letter is the Koszul pair of the corresponding summand of `rowPiece`.
* `KhovanovRozansky.Rasmussen.rowPair_eq_of_forall_ne`: the Koszul pair at another mark is the
  same in every resolution.
* `KhovanovRozansky.Rasmussen.sum_rowShift`, `cubeDegree_vertexRes`, `negOnePow_sum_deg_lt`: the
  grading shift, the cohomological degree and the sign of an edge at a vertex.
-/

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The Koszul pair at the second mark of the `j`-th letter, for `α = u₂`, `β = x₁ - x₃`,
`γ = x₄ - x₁` of `rowPiece n w j`: `(α, β γ)` at a wide edge, and `(-(α β), -γ)` at the
oriented resolution. -/
theorem rowPair_secondMark_eq_row (ε : Fin w.length → Bool) (j : Fin w.length) :
    rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε (secondMark w j) =
      if ε j then
        (wideEdgeU₂ n (MvPolynomial.X (below w j (rightPos (w.get j).1)))
            (MvPolynomial.X (below w j (leftPos (w.get j).1)))
            (MvPolynomial.X (above w j (leftPos (w.get j).1)))
            (MvPolynomial.X (above w j (rightPos (w.get j).1))),
          (MvPolynomial.X (below w j (rightPos (w.get j).1)) -
              MvPolynomial.X (above w j (leftPos (w.get j).1))) *
            (MvPolynomial.X (above w j (rightPos (w.get j).1)) -
              MvPolynomial.X (below w j (rightPos (w.get j).1))))
      else
        (-(wideEdgeU₂ n (MvPolynomial.X (below w j (rightPos (w.get j).1)))
            (MvPolynomial.X (below w j (leftPos (w.get j).1)))
            (MvPolynomial.X (above w j (leftPos (w.get j).1)))
            (MvPolynomial.X (above w j (rightPos (w.get j).1))) *
            (MvPolynomial.X (below w j (rightPos (w.get j).1)) -
              MvPolynomial.X (above w j (leftPos (w.get j).1)))),
          -(MvPolynomial.X (above w j (rightPos (w.get j).1)) -
              MvPolynomial.X (below w j (rightPos (w.get j).1)))) := by
  rw [rowPair_secondMark, secondRow,
    wideEdgeU₂_swap n (MvPolynomial.X (below w j (leftPos (w.get j).1)))
      (MvPolynomial.X (below w j (rightPos (w.get j).1)))
      (MvPolynomial.X (above w j (rightPos (w.get j).1)))
      (MvPolynomial.X (above w j (leftPos (w.get j).1)))]
  split_ifs
  · exact Prod.ext rfl (by ring)
  · exact Prod.ext (by ring) (by ring)

/-- At a mark that is not a second mark the Koszul pair is the same in every resolution. -/
theorem rowPair_eq_of_forall_ne {A : Type*} [CommRing A] (x : Mark w → A)
    (ε ε' : Fin w.length → Bool) (r : Mark w) (hr : ∀ j, r ≠ secondMark w j) :
    rowPair n w x ε r = rowPair n w x ε' r := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero => rfl
  | succ j =>
    change rowPair n w x ε (below w j s) = rowPair n w x ε' (below w j s)
    have hs : s ≠ rightPos (w.get j).1 := by
      rintro rfl
      exact hr j rfl
    rw [rowPair_below, rowPair_below, if_neg hs, if_neg hs]

/-- The element `x₄ - x₂` of the `j`-th crossing is the opposite of `β = x₁ - x₃` of
`rowPiece n w j`. -/
theorem chiFactor_eq_neg (j : Fin w.length) :
    chiFactor w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) j =
      -(MvPolynomial.X (below w j (rightPos (w.get j).1)) -
        MvPolynomial.X (above w j (leftPos (w.get j).1))) := by
  rw [chiFactor, secondMark, neg_sub]

/-- The sum over the letters of the grading shifts of the summands of `rowPiece` at the vertex
`t` of the cube: `1 - n` and `-1 - n` for the first and the second summand of the inverse of a
generator, `n - 1` for both summands of a generator. -/
theorem sum_rowShift (t : Fin w.length → Bool) :
    (∑ j : Fin w.length,
        if (w.get j).2 then (n : ℤ) - 1 else if t j then -1 + -(n : ℤ) else 1 - n) =
      (n - 1) * writhe w -
        2 * ((Finset.univ.filter fun j : Fin w.length =>
          vertexRes w t j = true ∧ (w.get j).2 = false).card : ℤ) := by
  have h := sum_map_ite_nat_sub_shift w n t
  rw [sum_map_ite_nat] at h
  have hfilter : (Finset.univ.filter fun j : Fin w.length =>
      vertexRes w t j = true ∧ (w.get j).2 = false) =
      Finset.univ.filter fun j : Fin w.length => t j = true ∧ (w.get j).2 = false :=
    Finset.filter_congr fun j _ => and_congr_left fun hj => by
      rw [vertexRes, hj]
      simp
  have hsum : (∑ j : Fin w.length,
      if (w.get j).2 then (n : ℤ) - 1 else if t j then -1 + -(n : ℤ) else 1 - n) =
      ∑ j : Fin w.length, if (w.get j).2 then (n : ℤ) - 1 else if t j then -1 - n else 1 - n :=
    Finset.sum_congr rfl fun j _ => by rw [← sub_eq_add_neg]
  rw [hfilter, hsum]
  linarith

/-- The cube degree of the resolution of a vertex is the sum of the cohomological degrees of
its summands: `0`, `1` at the inverse of a generator and `-1`, `0` at a generator. -/
theorem cubeDegree_vertexRes (t : Fin w.length → Bool) :
    cubeDegree w (vertexRes w t) =
      ∑ j : Fin w.length,
        if (w.get j).2 then (if t j then (0 : ℤ) else -1) else (if t j then 1 else 0) := by
  rw [cubeDegree]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vertexRes]
  cases (w.get j).2 <;> cases t j <;> rfl

/-- The sign of the edge in direction `j` at the vertex `t`: the parity of the sum of the
cohomological degrees of the summands before `j` is the parity of the number of wide edges
before `j`. -/
theorem negOnePow_sum_deg_lt (t : Fin w.length → Bool) (j : Fin w.length) :
    (((∑ l ∈ Finset.univ.filter (· < j),
        if (w.get l).2 then (if t l then (0 : ℤ) else -1) else (if t l then 1 else 0)).negOnePow :
          ℤ) : MvPolynomial (Mark w) ℚ) =
      (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card := by
  have key : (∑ l ∈ Finset.univ.filter (· < j),
      if (w.get l).2 then (if t l then (0 : ℤ) else -1) else (if t l then 1 else 0)).negOnePow =
      (((Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card :
        ℕ) : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_sub_distrib, even_iff_two_dvd]
    refine Finset.dvd_sum fun l _ => ?_
    rw [vertexRes]
    cases (w.get l).2 <;> cases t l <;> decide
  rw [key, Int.cast_negOnePow_natCast]

end Rasmussen

end KhovanovRozansky
