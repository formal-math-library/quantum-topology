import Canon.Other.Proofs.Lemmas.LinearAlgebra.Alternant
import Canon.Published2.GlWeight

/-!
# Two forms of Weyl's dimension formula for the general linear group

`Canon.staircaseWeight` and `Canon.weylDimension` are the staircase and the dimension formula with
values in the integers and in the complex numbers. `Published2.GlWeight.staircase` and
`Published2.GlWeight.weylDimension` have values in the natural and in the rational numbers.

## Main results

* `Published2.Links.GlWeight.staircaseWeight_eq`
* `Published2.Links.GlWeight.weylDimension_eq`
-/

namespace Published2.Links.GlWeight

variable {n : ℕ}

/-- The two staircases have the same entries. -/
theorem staircaseWeight_eq (i : Fin n) :
    Canon.staircaseWeight n i = Published2.GlWeight.staircase n i := by
  simp only [Canon.staircaseWeight, Published2.GlWeight.staircase]
  omega

/-- The two forms of Weyl's dimension formula give the same number for every vector of integers. -/
theorem weylDimension_eq (γ : Fin n → ℤ) :
    Canon.weylDimension γ = Published2.GlWeight.weylDimension γ := by
  rw [Canon.weylDimension, Published2.GlWeight.weylDimension, Finset.prod_filter,
    Fintype.prod_prod_type, Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Rat.cast_prod, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [staircaseWeight_eq]

end Published2.Links.GlWeight
