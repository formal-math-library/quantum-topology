/-
The class of a point in the oriented bordism group.
-/
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# The class of a point

In the oriented bordism group of dimension zero the class of a point is not its own inverse: the
number of points, counted with signs, is a bordism invariant.

## Main result

* `Published3.Links.neg_mk_point_ne`
-/

open BordismB

namespace Published3.Links

/-- The class of a point is not its own inverse. -/
theorem neg_mk_point_ne : -BordismGroup.mk point ≠ BordismGroup.mk point := by
  intro h
  rw [← BordismGroup.mk_reverse] at h
  obtain ⟨W⟩ := BordismGroup.mk_eq_mk_iff.1 h
  have h1 := finsum_sign_eq_of_bordism W
  have h2 (f : EuclideanSpace ℝ (Fin 0) → ℤ) : ∑ᶠ x, f x = f 0 :=
    finsum_eq_single f 0 fun x hx => absurd (Subsingleton.elim x 0) hx
  have h3 := (h2 _).symm.trans (h1.trans (h2 _))
  rw [if_neg fun h => Module.Ray.ne_neg_self _ h.symm] at h3
  exact absurd (h3.trans (if_pos rfl)) (by decide)

end Published3.Links
