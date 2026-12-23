import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.Published.KacMoody.FiniteTypeCriterion

/-!
# Vinberg's criterion for the Cartan counterpart of an exchange matrix

The criterion `Published.KacMoody.FiniteTypeCriterion` for a real square matrix asks for a positive
vector with a positive image. `Cluster.FiniteType.DominantOn B S` is this criterion for the part on
`S` of the Cartan counterpart of `B`, if the diagonal entries of `B` on `S` are zero, as they are
for every exchange matrix.

If `B` has a nonzero diagonal entry, `Cluster.FiniteType.DominantOn` subtracts its absolute value,
and the Cartan counterpart does not contain it. Then `Cluster.FiniteType.DominantOn` is stronger.

## Main results

* `Published.Links.FiniteTypeCriterion.dominantOn_iff`: the two criteria agree.
* `Published.Links.FiniteTypeCriterion.finiteTypeCriterion_of_dominantOn`: one of them implies the
  other for every matrix.
* `Published.Links.FiniteTypeCriterion.exists_not_dominantOn`: they differ for a matrix with a
  nonzero diagonal entry.
-/

open scoped Matrix

namespace Published.Links.FiniteTypeCriterion

variable {ι : Type*} [DecidableEq ι]

/-- The part on `S` of the Cartan counterpart of an integer matrix, with real entries. -/
def counterpartOn (B : Matrix ι ι ℤ) (S : Finset ι) : Matrix S S ℝ :=
  (B.cartanCounterpart.submatrix (fun i : S => (i : ι)) fun i : S => (i : ι)).map Int.cast

variable {B : Matrix ι ι ℤ} {S : Finset ι}

/-- The image of a vector under the Cartan counterpart. -/
theorem counterpartOn_mulVec (u : S → ℝ) (i : S) :
    (counterpartOn B S *ᵥ u) i = (2 + |(B i i : ℝ)|) * u i - ∑ j : S, |(B i j : ℝ)| * u j := by
  have h (j : S) : counterpartOn B S i j * u j =
      (if i = j then (2 + |(B i i : ℝ)|) * u i else 0) - |(B i j : ℝ)| * u j := by
    simp only [counterpartOn, Matrix.map_apply, Matrix.submatrix_apply, Matrix.cartanCounterpart,
      Matrix.of_apply, Subtype.ext_iff]
    split_ifs with hij
    · rw [← Subtype.ext hij]
      push_cast
      ring
    · push_cast
      ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

/-- `Cluster.FiniteType.DominantOn` in terms of vectors on the subset. -/
theorem dominantOn_iff_exists : Cluster.FiniteType.DominantOn B S ↔
    ∃ u : S → ℝ, (∀ i, 0 < u i) ∧ ∀ i : S, ∑ j : S, |(B i j : ℝ)| * u j < 2 * u i := by
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨fun i => z i, fun i => hz i, fun i => ?_⟩
    rw [Finset.sum_coe_sort S fun j => |(B i j : ℝ)| * z j]
    exact h i i.2
  · rintro ⟨u, hu, h⟩
    refine ⟨fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 1, fun i => ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs
      exacts [hu _, one_pos]
    · rw [← Finset.sum_coe_sort S]
      simpa [hi] using h ⟨i, hi⟩

/-- **The two forms of Vinberg's criterion agree**: if the diagonal entries of `B` on `S` are zero,
`Cluster.FiniteType.DominantOn B S` holds exactly when the part on `S` of the Cartan counterpart of
`B` satisfies `Published.KacMoody.FiniteTypeCriterion`. -/
theorem dominantOn_iff (hB : ∀ i ∈ S, B i i = 0) : Cluster.FiniteType.DominantOn B S ↔
    KacMoody.FiniteTypeCriterion (counterpartOn B S) := by
  rw [dominantOn_iff_exists, KacMoody.FiniteTypeCriterion]
  simp only [counterpartOn_mulVec, fun i : S => hB i i.2, Int.cast_zero, abs_zero, add_zero,
    sub_pos]

/-- For every matrix `B`, `Cluster.FiniteType.DominantOn B S` implies that the part on `S` of the
Cartan counterpart of `B` satisfies `Published.KacMoody.FiniteTypeCriterion`. -/
theorem finiteTypeCriterion_of_dominantOn (h : Cluster.FiniteType.DominantOn B S) :
    KacMoody.FiniteTypeCriterion (counterpartOn B S) := by
  obtain ⟨u, hu, h⟩ := dominantOn_iff_exists.1 h
  refine ⟨u, hu, fun i => ?_⟩
  rw [counterpartOn_mulVec, sub_pos]
  exact (h i).trans_le (mul_le_mul_of_nonneg_right (by simp) (hu i).le)

/-- The two forms differ for a matrix with a nonzero diagonal entry: the Cartan counterpart of the
matrix with the one entry `2` satisfies `Published.KacMoody.FiniteTypeCriterion`, and the matrix
does not satisfy `Cluster.FiniteType.DominantOn`. -/
theorem exists_not_dominantOn : ∃ (B : Matrix (Fin 1) (Fin 1) ℤ) (S : Finset (Fin 1)),
    KacMoody.FiniteTypeCriterion (counterpartOn B S) ∧ ¬Cluster.FiniteType.DominantOn B S := by
  refine ⟨Matrix.of fun _ _ => 2, Finset.univ, ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩, ?_⟩
  · rw [counterpartOn_mulVec]
    simp
  · rintro ⟨z, -, h⟩
    simpa using h 0 (Finset.mem_univ 0)

end Published.Links.FiniteTypeCriterion
