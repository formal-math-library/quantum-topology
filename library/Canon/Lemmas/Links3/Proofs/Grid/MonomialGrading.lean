/-
The degree and the level of the monomials of a grid complex in the proofs on concordance.
-/
import Canon.Lemmas.GridConcordance.Hat.Basis
import Canon.Published3.Grid.MonomialGrading

/-!
# The gradings of the monomials of a grid complex

The proofs on concordance give every monomial of the grid complex a degree and a level.  The first
is the official Maslov grading and the second the official total Alexander grading, which is an
integer.

## Main results

* `Published3.Links.hatDegree_eq_monomialMaslov`: the degrees.
* `Published3.Links.hatLevel_eq_monomialAlexander`: the levels.
-/

namespace Published3.Links

variable {n : ℕ} (G : Grid.Diagram n) (x : Grid.State n) (m : Fin n → ℕ)

/-- **The degree** of a monomial in the proofs is its official Maslov grading. -/
theorem hatDegree_eq_monomialMaslov :
    GridConcordance.hatDegree G (x, m) = Published3.Grid.monomialMaslov G x m := rfl

/-- **The level** of a monomial in the proofs is its official total Alexander grading. -/
theorem hatLevel_eq_monomialAlexander :
    (GridConcordance.hatLevel G (x, m) : ℚ) = Published3.Grid.monomialAlexander G x m := by
  have h : ∑ i, (m i : ℚ) = ∑ c, ∑ i ∈ G.columns c, (m i : ℚ) :=
    (Finset.sum_fiberwise _ G.comp fun i => (m i : ℚ)).symm
  simp [GridConcordance.hatLevel, Published3.Grid.monomialAlexander, Grid.Diagram.generatorDegree,
    Grid.Diagram.totalAlexander_cast, h]

end Published3.Links
