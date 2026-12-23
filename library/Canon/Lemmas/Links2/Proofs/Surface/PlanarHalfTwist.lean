import Canon.Lemmas.Surface.PlanarHalfTwist
import Canon.Published2.HalfTwist

/-!
# The explicit isotopy of a half twist

The proofs about surfaces use one explicit isotopy of the plane that exchanges two discs by half a
turn. It is an exchange of these discs in the official sense, for each of the two senses of the
turn, and so its end is a half twist.

## Main results

* `Published2.Links.PlanarHalfTwist.isExchange`
* `Published2.Links.PlanarHalfTwist.isHalfTwist`
-/

open Surface.PlanarHalfTwist

noncomputable section

namespace Published2.Links.PlanarHalfTwist

/-- The homeomorphisms of the explicit isotopy. -/
def homeomorph (s : ℤˣ) (t : unitInterval) : ℂ ≃ₜ ℂ where
  toFun z := isotopy s (t, z)
  invFun z := inverse s (t, z)
  left_inv := inverse_isotopy s t
  right_inv := isotopy_inverse s t
  continuous_toFun := (contDiff_isotopy s).continuous.comp (by fun_prop)
  continuous_invFun := (contDiff_inverse s).continuous.comp (by fun_prop)

/-- The explicit isotopy exchanges the discs of radius `1 / 8` about `1 / 4` and `-1 / 4` by half a
turn, inside the disc of radius `1 / 2` about the origin. -/
theorem isExchange (s : ℤˣ) :
    HalfTwist.IsExchange 0 (1 / 4) (1 / 8) (1 / 2) s (homeomorph s) where
  ne_zero := by norm_num
  radius_nonneg := by norm_num
  continuous := (contDiff_isotopy s).continuous.comp (by fun_prop)
  apply_zero := isotopy_zero s
  apply_add t z hz := by
    simpa [homeomorph, div_eq_mul_inv] using isotopy_right s t (z := z) (by simpa using hz)
  apply_sub t z hz := by
    simpa [homeomorph, neg_div, div_eq_mul_inv] using
      isotopy_left s t (z := z) (by simpa using hz)
  apply_eq_self t z hz := isotopy_of_le s t (by simpa using hz)

/-- The end of the explicit isotopy is a half twist. -/
theorem isHalfTwist (s : ℤˣ) :
    HalfTwist.IsHalfTwist 0 (1 / 4) (1 / 8) (1 / 2) s (homeomorph s 1) :=
  ⟨_, isExchange s, rfl⟩

end Published2.Links.PlanarHalfTwist

end
