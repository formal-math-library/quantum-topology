/-
Restriction to the graphs of the right translations, and extension by zero.
-/
import Canon.Published2.RegularAlgebra.Galois

/-!
# The graphs of the right translations cover the square of a group

## Main results

* `Published2.RegularAlgebra.extend_restrict`: extension from a graph followed by restriction to a
  graph is the identity if the graphs agree, and zero otherwise.
* `Published2.RegularAlgebra.sum_restrict_extend`: a function on the square of the group is the sum
  of its parts on the graphs.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace Published2.RegularAlgebra

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The value of a restriction. -/
theorem restrict_tmul (g : G) (a b : G → k) :
    (restrict k G g).hom (a ⊗ₜ[k] b) = fun x => a x * b (x * g) :=
  rfl

/-- The restriction of the indicator function of a pair. -/
theorem restrict_single [DecidableEq G] (g x y : G) :
    (restrict k G g).hom (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) =
      if x * g = y then Pi.single x (1 : k) else 0 := by
  rw [restrict_tmul]
  funext z
  obtain rfl | hz := eq_or_ne z x
  · by_cases h : z * g = y <;> simp [h]
  · by_cases h : x * g = y <;> simp [h, hz]

variable [Fintype G]

/-- The extension of the indicator function of a point. -/
theorem extend_single [DecidableEq G] (g x : G) :
    (extend k G g).hom (Pi.single x 1) = Pi.single x (1 : k) ⊗ₜ[k] Pi.single (x * g) (1 : k) := by
  simp [extend]
  congr!

/-- The graphs of different translations are disjoint. -/
theorem extend_restrict [DecidableEq G] (g h : G) :
    extend k G g ≫ restrict k G h = if g = h then 𝟙 _ else 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_))
  change (restrict k G h).hom ((extend k G g).hom (Pi.single x 1)) = _
  rw [extend_single, restrict_single]
  obtain rfl | hgh := eq_or_ne g h
  · simp
  · simp [hgh, Ne.symm hgh]

/-- The graphs of the translations cover the square of the group. -/
theorem sum_restrict_extend : ∑ g, restrict k G g ≫ extend k G g = 𝟙 _ := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext
    (LinearMap.pi_ext' fun x => LinearMap.ext_ring
      (LinearMap.pi_ext' fun y => LinearMap.ext_ring ?_))))
  have h : ∀ g, (extend k G g).hom ((restrict k G g).hom (Pi.single x 1 ⊗ₜ[k] Pi.single y 1)) =
      if g = x⁻¹ * y then Pi.single x 1 ⊗ₜ[k] Pi.single y (1 : k) else 0 := fun g => by
    rw [restrict_single]
    obtain rfl | hg := eq_or_ne g (x⁻¹ * y)
    · rw [if_pos (mul_inv_cancel_left x y), if_pos rfl, extend_single, mul_inv_cancel_left]
    · simp [hg, mt eq_inv_mul_of_mul_eq hg]
  simp [Rep.sum_hom, Representation.IntertwiningMap.sum_apply, h]

end Published2.RegularAlgebra
