import Canon.HigherCat.KMonoidal
import Canon.HigherCat.NCategory
import Canon.Lemmas.HigherCat.DiscreteSegalMonoid
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Spaces as 0-categories

A homotopically discrete Kan complex, as the constant diagram without any direction, is a
0-category and is its own delooping of no layer; a set is one.

## Main results

* `HigherCat.isNCategory_const_of_isHomotopicallyDiscrete`: these spaces are 0-categories.
* `HigherCat.isNCategory_const_of_discrete`: sets are 0-categories.
* `HigherCat.isKMonoidal_zero_const_of_kanComplex`: Kan complexes are 0-monoidal.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A homotopically discrete Kan complex is a 0-category. -/
theorem isNCategory_const_of_isHomotopicallyDiscrete (K : SSet.{u}) [SSet.KanComplex K]
    (hd : IsHomotopicallyDiscrete K) : IsNCategory (NUpleSimplicialSpace.const 0 K) :=
  ⟨isCompleteNFoldSegal_const_of_kanComplex 0 K, hd⟩

/-- A set, as a discrete space, is a 0-category. -/
theorem isNCategory_const_of_discrete (T : Type u) :
    IsNCategory (NUpleSimplicialSpace.const 0 (discrete.obj T)) :=
  have := discrete_kanComplex T
  isNCategory_const_of_isHomotopicallyDiscrete _
    (isWeakEquivalence_toComponentsSSet_app_of_discrete (isWeakEquivalence_id _))

/-- A Kan complex, as a diagram without any direction, is 0-monoidal. -/
theorem isKMonoidal_zero_const_of_kanComplex (K : SSet.{u}) [SSet.KanComplex K] :
    IsKMonoidal 0 0 (NUpleSimplicialSpace.const (0 + 0) K) :=
  ⟨⟨isNFoldSegal_const _ _, fun _ => inferInstanceAs (SSet.KanComplex K), fun i _ => i.elim0,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun j hj => absurd hj (Nat.succ_ne_zero j)⟩

end HigherCat
