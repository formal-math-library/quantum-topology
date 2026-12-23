/-
The components of the Khovanov differential at two crossings anticommute.
-/
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.EdgeMapCommute

/-!
# The components of the Khovanov differential anticommute

The square faces of the cube of smoothings of a planar diagram commute when the maps of the
edges are taken without signs, and the signs of the edges make them anticommute: the components
of the differential at two different crossings anticommute, and a component has square zero.

## Main results

* `KhovanovB.differentialComponent_comp_apply`: the coefficients of the composite of the
  components at two crossings.
* `KhovanovB.sum_edgeSign_mul_edgeIncidence_anticomm`: for a planar diagram the signed matrices
  of the edges at two different crossings anticommute.
* `KhovanovB.differentialComponent_comp_anticomm`: for a planar diagram the components at two
  different crossings anticommute.
* `KhovanovB.differentialComponent_comp_self`: a component has square zero.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The entry of the matrix of the component at `k` is the entry of the edges that change `k`,
with the sign of the edge. -/
theorem differentialComponent_entry (k : D.Crossing) (x y : EnhancedState D) :
    (if x.state k = false ∧ y.state k = true then (incidence D x y : R) else 0) =
      ((edgeSign x.state k * edgeIncidence mulCoeff comulCoeff D k x y : ℤ) : R) := by
  by_cases h : x.state k = false ∧ y.state k = true
  · rw [if_pos h, incidence_eq_edgeSign_mul k x y h.1 h.2]
  · have h1 : edgeIncidence mulCoeff comulCoeff D k x y = 0 := by
      by_contra h0
      obtain ⟨h2, h3⟩ := edgeIncidence_ne_zero h0
      exact h ⟨h2, by rw [h3, Function.update_self]⟩
    rw [if_neg h, h1, mul_zero, Int.cast_zero]

/-- The coefficients of the composite of the components at two crossings. -/
theorem differentialComponent_comp_apply (c c' : D.Crossing) (f : EnhancedState D → R)
    (z : EnhancedState D) :
    differentialComponent R D c (differentialComponent R D c' f) z =
      ∑ x, f x * ((∑ y, (edgeSign x.state c' * edgeIncidence mulCoeff comulCoeff D c' x y) *
        (edgeSign y.state c * edgeIncidence mulCoeff comulCoeff D c y z) : ℤ) : R) := by
  rw [differentialComponent_apply]
  simp only [differentialComponent_apply, differentialComponent_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-- For a planar diagram the signed matrices of the edges at two different crossings
anticommute: the square faces of the cube anticommute when the maps of the edges carry their
signs. -/
theorem sum_edgeSign_mul_edgeIncidence_anticomm (h : D.IsPlanar) {c c' : D.Crossing}
    (hne : c ≠ c') (x z : EnhancedState D) :
    ∑ y, (edgeSign x.state c' * edgeIncidence mulCoeff comulCoeff D c' x y) *
        (edgeSign y.state c * edgeIncidence mulCoeff comulCoeff D c y z) +
      ∑ y, (edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y) *
        (edgeSign y.state c' * edgeIncidence mulCoeff comulCoeff D c' y z) = 0 := by
  have key : ∀ (k k' : D.Crossing) (y : EnhancedState D),
      (edgeSign x.state k * edgeIncidence mulCoeff comulCoeff D k x y) *
        (edgeSign y.state k' * edgeIncidence mulCoeff comulCoeff D k' y z) =
      (edgeSign x.state k * edgeSign (Function.update x.state k true) k') *
        (edgeIncidence mulCoeff comulCoeff D k x y *
          edgeIncidence mulCoeff comulCoeff D k' y z) := by
    intro k k' y
    by_cases h0 : edgeIncidence mulCoeff comulCoeff D k x y = 0
    · rw [h0]; ring
    · obtain ⟨-, h2⟩ := edgeIncidence_ne_zero h0
      rw [h2]; ring
  simp only [key, ← Finset.mul_sum]
  rw [sum_edgeIncidence_mul_comm h hne x z]
  by_cases hc' : x.state c' = false
  · by_cases hc : x.state c = false
    · have h2 : edgeSign x.state c * edgeSign (Function.update x.state c true) c' =
          -(edgeSign x.state c' * edgeSign (Function.update x.state c' true) c) :=
        CubeCommutes.edgeSign_antisymm x.state hne hc hc'
      rw [h2]; ring
    · have h0 : ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
          edgeIncidence mulCoeff comulCoeff D c y z = 0 := by
        rw [← sum_edgeIncidence_mul_comm h hne x z]
        refine Finset.sum_eq_zero fun y _ => ?_
        have h3 : edgeIncidence mulCoeff comulCoeff D c x y = 0 := by
          by_contra h4
          exact hc (edgeIncidence_ne_zero h4).1
        rw [h3, zero_mul]
      rw [h0, mul_zero, mul_zero, add_zero]
  · have h0 : ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
        edgeIncidence mulCoeff comulCoeff D c y z = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have h3 : edgeIncidence mulCoeff comulCoeff D c' x y = 0 := by
        by_contra h4
        exact hc' (edgeIncidence_ne_zero h4).1
      rw [h3, zero_mul]
    rw [h0, mul_zero, mul_zero, add_zero]

/-- For a planar diagram the components of the Khovanov differential at two different crossings
anticommute. -/
theorem differentialComponent_comp_anticomm (h : D.IsPlanar) {c c' : D.Crossing} (hne : c ≠ c') :
    differentialComponent R D c ∘ₗ differentialComponent R D c' +
      differentialComponent R D c' ∘ₗ differentialComponent R D c = 0 := by
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Pi.add_apply,
    differentialComponent_comp_apply, differentialComponent_comp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← mul_add, ← Int.cast_add, sum_edgeSign_mul_edgeIncidence_anticomm h hne x z,
    Int.cast_zero, mul_zero]

/-- The component of the Khovanov differential at a crossing has square zero. -/
theorem differentialComponent_comp_self (c : D.Crossing) :
    differentialComponent R D c ∘ₗ differentialComponent R D c = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  refine differentialComponent_eq_zero R fun x hx => ?_
  by_contra h
  exact hx (differentialComponent_apply_of_false R c f (Bool.eq_false_iff.2 h))

end KhovanovB
