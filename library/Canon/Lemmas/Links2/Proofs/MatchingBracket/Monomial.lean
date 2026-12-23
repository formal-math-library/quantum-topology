import Canon.Bridge.Proofs.GilmerMasbaum.RowBrackets
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.RowBend
import Canon.Published2.MatchingBracket

/-!
# Bracket monomials of vectors of the plane

The bracket of two vectors of the plane is their determinant. The proofs multiply the brackets of a
list of pairs of vectors, and those of the arcs of a planar matching of a row whose points carry
vectors of two variables. These are the official bracket monomials of a tableau with rows of two
entries and of a crossingless matching.

## Main results

* `Published2.Links.MatchingBracket.monomial_eq`: the monomial of a list of pairs.
* `Published2.Links.MatchingBracket.rowBracket_eq`: the monomial of a matching.
-/

noncomputable section

open Canon

namespace Published2.Links.MatchingBracket

/-- The bracket of two vectors of the plane is the determinant of the matrix with these rows. -/
theorem bracket_eq_det {ι C : Type*} [CommRing C] (u v : ι → C) (i : Fin 2 → ι) :
    BracketMonomial.bracket u v (i 0) (i 1) =
      ((Matrix.of fun a => ![u a, v a]).submatrix i id).det := by
  rw [Matrix.det_fin_two]
  rfl

/-- For every family of vectors of the plane over a commutative ring and every list of pairs of
indices, the product of the brackets of the pairs is the official bracket monomial of the tableau
whose rows are the pairs. -/
theorem monomial_eq {ι C : Type*} [CommRing C] (u v : ι → C) (E : List (ι × ι)) :
    BracketMonomial.monomial u v E =
      Published2.MatchingBracket.monomial (Matrix.of fun a => ![u a, v a])
        (E.map fun e => ![e.1, e.2]) := by
  rw [BracketMonomial.monomial, Published2.MatchingBracket.monomial, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun e _ => bracket_eq_det u v ![e.1, e.2])

/-- For every planar matching of a row whose points carry labels, the product over the arcs of the
brackets of the vectors of the two labels is the official bracket monomial of the matching, each
point having the vector of its label. -/
theorem rowBracket_eq (κ : Type*) [CommRing κ] {n g : ℕ} (blk : Fin n → Fin g)
    (D : PlanarMatching 0 n) :
    PlanarMatching.rowBracket κ blk D =
      Published2.MatchingBracket.ofMatching
        (Matrix.of fun x => ![PlanarMatching.fstVar κ (blk x), PlanarMatching.sndVar κ (blk x)])
        (TemperleyLieb.topEquiv n D) := by
  rw [PlanarMatching.rowBracket, PlanarMatching.leftEnds, Published2.MatchingBracket.ofMatching]
  simp only [TemperleyLieb.rowMap_eq_partner]
  exact Finset.prod_congr rfl fun x _ => bracket_eq_det
    (fun x => PlanarMatching.fstVar κ (blk x)) (fun x => PlanarMatching.sndVar κ (blk x))
      ![x, (TemperleyLieb.topEquiv n D).partner x]

end Published2.Links.MatchingBracket
