import Canon.Lemmas.GarsideBaxter.AffineKPiOne.ParabolicInterval

/-!
# The interval below a parabolic Coxeter element

For a list `l` of simple reflections and a set `T` of indices the proofs use the set
`GarsideBaxter.belowParabolic M l T` of the elements below the product of the letters of `l` in `T`.
It is the official interval `GarsideBaxter.reflectionInterval` of that product, and every official
interval is of this form.
-/

namespace Published2.Links.ParabolicInterval

open GarsideBaxter CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B}

open Classical in
/-- The elements below the parabolic Coxeter element of `T` are the official interval below the
product of the letters of `l` that lie in `T`. -/
theorem belowParabolic_eq (l : List B) (T : Set B) :
    belowParabolic M l T = reflectionInterval M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd (l.filter fun b => decide (b ∈ T))) :=
  rfl

/-- For every word `l` the official interval below its product is the set of the proofs for the set
of all indices. -/
theorem belowParabolic_univ (l : List B) :
    belowParabolic M l Set.univ =
      reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) := by
  rw [belowParabolic_eq]
  simp

/-- Every official interval of the Coxeter group is one of the sets of the proofs. -/
theorem exists_belowParabolic_eq (w : M.Group) :
    ∃ (l : List B) (T : Set B),
      belowParabolic M l T = reflectionInterval M.toCoxeterSystem w := by
  obtain ⟨l, -, rfl⟩ := M.toCoxeterSystem.exists_isReduced w
  exact ⟨l, Set.univ, belowParabolic_univ l⟩

end Published2.Links.ParabolicInterval
