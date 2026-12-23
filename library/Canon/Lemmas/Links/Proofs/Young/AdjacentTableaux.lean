import Canon.Lemmas.Hecke.Seminormal.Connected
import Canon.Lemmas.Links.Young.StandardTableau
import Canon.Published.Young.AdjacentTableaux

/-!
# Adjacent standard tableaux in two versions

Two standard tableaux are adjacent if one arises from the other by exchanging two consecutive
numbers. `Published.Young.IsAdjacent` says this for tableaux that number the cells, and
`HeckeAlgebraB.Seminormal.Step` for tableaux that list the cells by their numbers.

## Main results

* `Published.Links.StandardTableau.step_iff`: the relations agree on the tableaux of any finite set
  of cells that are standard in both senses.
* `Published.Links.StandardTableau.step_stdEquiv_iff`: they agree on all standard tableaux of a
  convex set of cells, such as a Young diagram or a skew diagram.
-/

namespace Published.Links.StandardTableau

open HeckeAlgebraB.Seminormal HeckeAlgebraB.TensorRep Young

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- Two tableaux of a finite set of cells that are standard in both senses are adjacent for
`HeckeAlgebraB.Seminormal.Step` exactly when they are for `Published.Young.IsAdjacent`. -/
theorem step_iff {t u : D ≃ Fin m} (ht : IsStd D (fillingEquiv D m t : Fin m → ℕ × ℕ))
    (hu : IsStd D (fillingEquiv D m u : Fin m → ℕ × ℕ)) :
    Step ⟨_, ht⟩ ⟨_, hu⟩ ↔
      IsAdjacent ⟨t, isStandard_of_isStd ht⟩ ⟨u, isStandard_of_isStd hu⟩ := by
  have key : ∀ i j : Fin m, (fillingEquiv D m u : Fin m → ℕ × ℕ) =
      (fillingEquiv D m t : Fin m → ℕ × ℕ) ∘ Equiv.swap i j ↔ u = t.trans (Equiv.swap i j) := by
    intro i j
    rw [← Equiv.symm_bijective.1.eq_iff, Equiv.ext_iff, funext_iff]
    exact forall_congr' fun k => Subtype.ext_iff.symm
  constructor
  · rintro ⟨i, h⟩
    exact ⟨posL i, posR i, rfl, (key _ _).1 h⟩
  · rintro ⟨i, j, hij, h⟩
    have hi : (i : ℕ) < m - 1 := by omega
    refine ⟨⟨i, hi⟩, (key _ _).2 ?_⟩
    rwa [show posL ⟨i, hi⟩ = i from rfl, show posR ⟨i, hi⟩ = j from Fin.ext hij.symm]

/-- **Adjacent tableaux.** Two standard tableaux of a convex set of cells are adjacent for
`Published.Young.IsAdjacent` exactly when the corresponding tableaux are adjacent for
`HeckeAlgebraB.Seminormal.Step`. -/
theorem step_stdEquiv_iff (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t u : StandardTableau D m) :
    Step (stdEquiv hD t) (stdEquiv hD u) ↔ IsAdjacent t u :=
  step_iff ((isStd_iff hD t.1).2 t.2) ((isStd_iff hD u.1).2 u.2)

end Published.Links.StandardTableau
