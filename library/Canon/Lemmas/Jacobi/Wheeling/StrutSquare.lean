import Canon.Lemmas.Jacobi.Wheeling.StrutWheeling
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Jacobi.SO3Weight

/-!
# The wheeling map on the square of the strut

The first diagram that the wheeling map `∂_Ω` moves is the square of the strut, two struts side
by side: the term `Ω₂ = w₂ / 48` of the wheels element can be glued into it in eight ways, each
giving the wheel `w₂` with two spokes, so that `∂_Ω (⌢²) = ⌢² + 8 Ω₂ = ⌢² + w₂ / 6`. The wheel
`w₂` is not zero: the weight system of the cross product, with every leg evaluated on a unit
vector, takes the value `-2` on it.

## Main statements

* `Jacobi.wheel_two_rat_ne_zero`: the wheel with two spokes is not zero.
* `Jacobi.component_two_wheelsElement_eq`: the term of degree two of the wheels element is
  `w₂ / 48`.
* `Jacobi.wheelingMap_strut_sq`: the value of the wheeling map on the square of the strut.
-/

noncomputable section

namespace Jacobi

open Diagram TangleSpace GradedCompletion

/-- The edge of the wheel with two spokes to which a half-edge belongs: the spokes are `0`, `1`
and the rim edges `2`, `3`. -/
def spokeRimEdge : HalfEdge (Fin 2) (Fin 2) → Fin 4
  | Sum.inl (v, i) => ![![0, 2, 3], ![1, 3, 2]] v i
  | Sum.inr l => ![0, 1] l

/-- Every edge of the wheel with two spokes has a half-edge. -/
theorem spokeRimEdge_surjective : Function.Surjective spokeRimEdge := by decide

/-- Two half-edges of the wheel with two spokes lie on the same edge exactly when they are equal
or partners. -/
theorem spokeRimEdge_eq_iff : ∀ x y : HalfEdge (Fin 2) (Fin 2),
    spokeRimEdge x = spokeRimEdge y ↔ y = x ∨ y = (wheelGraph 2).pair x := by decide

/-- The state sum of the graph of the wheel with two spokes for the structure constants of the
cross product: `-2` when the two legs carry the same colour, and `0` otherwise. -/
theorem stateSum_epsilonInt_wheelGraph_two_eq : ∀ c : Fin 2 → Fin 3,
    (wheelGraph 2).stateSum epsilonInt c = if c 0 = c 1 then -2 else 0 := by
  intro c
  rw [stateSum_eq_sum_comp epsilonInt (wheelGraph 2) c spokeRimEdge spokeRimEdge_surjective
    spokeRimEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  revert c
  decide

/-- The wheel with two spokes is not zero in the space of open diagrams: the weight system of
the cross product, with every leg evaluated on a unit vector, takes the value `-2` on it. -/
theorem wheel_two_rat_ne_zero : wheel ℚ 2 ≠ 0 := by
  intro h
  have h2 := congrArg (so3Open ℚ ![1, 0, 0]) h
  rw [wheel, so3Open_of_intCast, map_zero] at h2
  change (∑ c : Fin 2 → Fin 3, (((wheelGraph 2).stateSum epsilonInt c : ℤ) : ℚ) *
    ((List.finRange 2).map fun l => (![1, 0, 0] : Fin 3 → ℚ) (c l)).prod) = 0 at h2
  simp only [stateSum_epsilonInt_wheelGraph_two_eq, sum_fin_succ_fun, sum_fin_zero_fun,
    Fin.sum_univ_three] at h2
  simp [List.finRange_succ] at h2

variable (k : Type*) [Field k] [CharZero k]

/-- The term of degree two of the wheels element is `b₂ w₂ = w₂ / 48`. -/
theorem component_two_wheelsElement_eq :
    component _ 2 (wheelsElement k) = (1 / 48 : k) • wheel k 2 := by
  obtain ⟨P, hΩ, hP0, -, hP⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ, component_two_exp hP0, hP 1, hP 2, modifiedBernoulli_one, modifiedBernoulli_two,
    map_zero, zero_smul, zero_mul, smul_zero, add_zero]
  congr 1
  simp

/-- The wheeling map on the square of the strut: the term of degree two of the wheels element
is glued into two struts in eight ways, `∂_Ω (⌢²) = ⌢² + 8 Ω₂`. -/
theorem wheelingMap_strut_sq :
    wheelingMap k () (Or.inl rfl) (of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2)
      = of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2
        + (8 : k) • component _ 2 (wheelsElement k) := by
  obtain ⟨N, hN⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) ()
    (of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2)
  have hN' := legsLE_mono k (fun _ : Unit => SiteKind.asterisk) () (Nat.le_add_right N 2) hN
  rw [wheelingMap_eq_diffOpUpTo k () (Or.inl rfl) hN', diffOpUpTo_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun d _ => diffOp_component_wheelsElement_strut_pow k d 2,
    show N + 2 + 1 = 3 + N from by omega, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, component_zero_wheelsElement,
    component_one_wheelsElement,
    Finset.sum_eq_zero fun d _ => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 < 3 + d), zero_mul, zero_mul, Nat.cast_zero,
        zero_smul]]
  norm_num

end Jacobi

end
