/-
The component of the Khovanov differential at a crossing: first lemmas.
-/
import Canon.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.EdgeMap

/-!
# The component of the Khovanov differential at a crossing: first lemmas

## Main results

* `KhovanovB.differentialComponent_apply_of_true`, `KhovanovB.differentialComponent_apply_of_false`,
  `KhovanovB.differentialComponent_eq_zero`: the coefficients of the component of a chain over the
  0-smoothing are those of its differential at the states with the 1-smoothing and vanish at the
  other states, and the component kills the chains over the 1-smoothing;
* `KhovanovB.differentialComponent_eq_edgeMap`: the component is the map of the edges that change
  the crossing, with the signs of the edges;
* `KhovanovB.differential_eq_sum_differentialComponent`: the differential is the sum of its
  components;
* `KhovanovB.differentialComponent_eq_of_differential_eq`: the component of a chain over the
  0-smoothing, read off from a decomposition of its differential.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The coefficients of the component at `c` of a chain. -/
theorem differentialComponent_apply (c : D.Crossing) (f : EnhancedState D → R)
    (y : EnhancedState D) :
    differentialComponent R D c f y =
      ∑ x, f x * (if x.state c = false ∧ y.state c = true then (incidence D x y : R) else 0) :=
  rfl

/-- At an enhanced state with the 1-smoothing at `c`, the component of a chain over the
0-smoothing at `c` has the coefficient of the differential of the chain. -/
theorem differentialComponent_apply_of_true {c : D.Crossing} {f : EnhancedState D → R}
    (hf : ∀ x, f x ≠ 0 → x.state c = false) {y : EnhancedState D} (hy : y.state c = true) :
    differentialComponent R D c f y = differential R D f y := by
  rw [differentialComponent_apply, differential_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : f x = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [if_pos ⟨hf x h0, hy⟩]

/-- The component at `c` of a chain vanishes at the enhanced states with the 0-smoothing at
`c`. -/
theorem differentialComponent_apply_of_false (c : D.Crossing) (f : EnhancedState D → R)
    {y : EnhancedState D} (hy : y.state c = false) : differentialComponent R D c f y = 0 := by
  rw [differentialComponent_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg fun h => Bool.false_ne_true (hy.symm.trans h.2), mul_zero]

/-- The component at `c` kills the chains over the states with the 1-smoothing at `c`. -/
theorem differentialComponent_eq_zero {c : D.Crossing} {f : EnhancedState D → R}
    (hf : ∀ x, f x ≠ 0 → x.state c = true) : differentialComponent R D c f = 0 := by
  funext y
  rw [differentialComponent_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h0 : f x = 0
  · rw [h0, zero_mul]
  · rw [if_neg fun h => Bool.false_ne_true (h.1.symm.trans (hf x h0)), mul_zero]

/-- The component at `c` is the map of the edges of the cube that change `c`, applied to the
chain with the signs of the edges. -/
theorem differentialComponent_eq_edgeMap (c : D.Crossing) (f : EnhancedState D → R) :
    differentialComponent R D c f = edgeMap R D c fun x => (edgeSign x.state c : R) * f x := by
  funext y
  rw [differentialComponent_apply, edgeMap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.state c = false ∧ y.state c = true
  · rw [if_pos h, incidence_eq_edgeSign_mul c x y h.1 h.2, Int.cast_mul]
    ring
  · have h1 : edgeIncidence mulCoeff comulCoeff D c x y = 0 := by
      by_contra h0
      obtain ⟨h2, h3⟩ := edgeIncidence_ne_zero h0
      exact h ⟨h2, by rw [h3, Function.update_self]⟩
    rw [if_neg h, h1, Int.cast_zero, mul_zero, mul_zero]

/-- The Khovanov differential is the sum of its components at the crossings. -/
theorem differential_eq_sum_differentialComponent (D : PD) :
    differential R D = ∑ c, differentialComponent R D c := by
  refine LinearMap.ext fun f => ?_
  rw [differential_eq_sum_edgeMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => (differentialComponent_eq_edgeMap R c f).symm

/-- If the differential of a chain `f` over the 0-smoothing at `c` is the sum of a chain `g` over
the 1-smoothing at `c` and a chain `w` over the 0-smoothing at `c`, then the component of `f` at
`c` is `g`. -/
theorem differentialComponent_eq_of_differential_eq {c : D.Crossing}
    {f g w : EnhancedState D → R} (hf : ∀ x, f x ≠ 0 → x.state c = false)
    (hg : ∀ x, g x ≠ 0 → x.state c = true) (hw : ∀ x, w x ≠ 0 → x.state c = false)
    (h : differential R D f = g + w) : differentialComponent R D c f = g := by
  funext y
  by_cases hy : y.state c = true
  · have hwy : w y = 0 := by
      by_contra h0
      exact Bool.false_ne_true ((hw y h0).symm.trans hy)
    rw [differentialComponent_apply_of_true R hf hy, h, Pi.add_apply, hwy, add_zero]
  · rw [differentialComponent_apply_of_false R c f (Bool.eq_false_iff.2 hy)]
    by_contra h0
    exact hy (hg y (Ne.symm h0))

end KhovanovB
