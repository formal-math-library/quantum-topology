import Canon.Lemmas.Grid.Concordance.ClusterFamily
import Canon.Lemmas.Grid.Concordance.PlacementDegree
import Canon.Published3.Grid.MonomialGrading

/-!
# The total Alexander filtration of a grid complex: two versions that agree

The proofs on grid cobordisms filter the grid complex over the field with two elements by
`Grid.Diagram.totalLevel`, and grade its monomials by `Grid.placementDegree`, a pair of numbers that
makes sense for any placement of the decorations. For the decorations of a grid diagram these are
the official filtration `Published3.Grid.totalAlexanderFiltration` and, up to a constant, the
official gradings `Published3.Grid.monomialMaslov` and `Published3.Grid.monomialAlexander`.

## Main results

* `Published3.Links.TotalAlexander.totalLevel_eq`: the filtrations are equal.
* `Published3.Links.TotalAlexander.placementDegree_eq`: the gradings agree, the second one after
  doubling and a shift by the grid number minus the number of components.
-/

namespace Published3.Links.TotalAlexander

open _root_.Grid

variable {n : ℕ} (G : Diagram n)

/-- The total Alexander grading of a monomial is the total Alexander function of its state minus
the sum of the exponents. -/
theorem monomialAlexander_eq (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    Published3.Grid.monomialAlexander G x m = ((G.totalAlexander x - ∑ i, (m i : ℤ) : ℤ) : ℚ) := by
  have h : ∑ c, ∑ i ∈ G.columns c, (m i : ℚ) = ∑ i, (m i : ℚ) :=
    Finset.sum_fiberwise Finset.univ G.comp fun i => (m i : ℚ)
  push_cast
  rw [G.totalAlexander_cast, ← h, ← Finset.sum_sub_distrib]
  rfl

/-- **The filtration.** The level `K` of the filtration `Grid.Diagram.totalLevel` of the grid
complex over the field with two elements is the level `K` of the official total Alexander
filtration. -/
theorem totalLevel_eq (K : ℤ) :
    G.totalLevel K = Published3.Grid.totalAlexanderFiltration G (ZMod 2) K := by
  simp only [Diagram.totalLevel, Published3.Grid.totalAlexanderFiltration, monomialAlexander_eq,
    Int.cast_le]

/-- **The gradings.** For the decorations of a grid diagram with `n` columns and `l` components,
`Grid.placementDegree` of a monomial consists of its Maslov grading and of twice its total Alexander
grading plus `n - l`. -/
theorem placementDegree_eq (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    (placementDegree G.O G.X (x, m)).1 = Published3.Grid.monomialMaslov G x m ∧
      ((placementDegree G.O G.X (x, m)).2 : ℚ) =
        2 * Published3.Grid.monomialAlexander G x m + ((n : ℚ) - Fintype.card G.Component) := by
  refine ⟨G.placementDegree_fst G.X (x, m), ?_⟩
  rw [monomialAlexander_eq]
  have h := G.two_mul_totalAlexander_add x
  simp only [placementDegree]
  rw [← h]
  push_cast
  ring

end Published3.Links.TotalAlexander
