/-
Free loops in the circle: the conjugacy class of a self-map of the circle is its degree.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleMaps

/-!
# Free loops in the circle

The fundamental group of the circle is infinite cyclic (`Circle.fundamentalGroupEquiv`), and a
continuous self-map `γ` of the circle has a degree (`Circle.degree`).  This file links the two.

* `Circle.fundamentalGroupEquiv_map`: a self-map of the circle acts on winding numbers as
  multiplication by its degree.
* `Circle.fundamentalGroupEquiv_circleClass`: the loop around `γ` has winding number `degree γ`.
* `Circle.representsLoop_iff`: the elements of the fundamental group of the circle that represent
  the free loop `γ` are the elements of winding number `degree γ`.
* `Circle.degree_eq_one_or_neg_one_of_injective`: an injective self-map of the circle has degree
  `1` or `-1`.
-/

open Topology unitInterval

namespace Circle

/-- A continuous self-map of the circle acts on the fundamental group, at every base point, as
the power map with exponent its degree: it multiplies winding numbers by the degree. -/
theorem fundamentalGroupEquiv_map (γ : C(Circle, Circle)) (z : Circle)
    (α : FundamentalGroup Circle z) :
    fundamentalGroupEquiv (γ z) (FundamentalGroup.map γ z α) =
      (fundamentalGroupEquiv z α) ^ degree γ := by
  obtain ⟨Φ, hΦ⟩ := exists_lift γ
  exact Circle.isAddQuotientCoveringMap_exp.windingEquiv_map (by positivity)
    Circle.isAddQuotientCoveringMap_exp (by positivity) γ Φ hΦ (degree γ)
    (lift_add_two_pi Φ.continuous hΦ) z α

/-- The loop `t ↦ exp (2πit)` has winding number one. -/
theorem fundamentalGroupEquiv_circleClass_id :
    fundamentalGroupEquiv 1 (FundamentalGroup.circleClass (ContinuousMap.id Circle)) =
      Multiplicative.ofAdd 1 := by
  refine (fundamentalGroupEquiv_apply_eq_iff
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle))
    ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => rfl) 1).2 ?_
  simp

/-- The winding number of the loop around a self-map `γ` of the circle is the degree of `γ`. -/
theorem fundamentalGroupEquiv_circleClass (γ : C(Circle, Circle)) :
    fundamentalGroupEquiv (γ 1) (FundamentalGroup.circleClass γ) =
      Multiplicative.ofAdd (degree γ) := by
  have h := fundamentalGroupEquiv_map γ 1 (FundamentalGroup.circleClass (ContinuousMap.id Circle))
  have h1 : FundamentalGroup.map γ 1 (FundamentalGroup.circleClass (ContinuousMap.id Circle)) =
      FundamentalGroup.circleClass γ := rfl
  rw [h1] at h
  rw [h, fundamentalGroupEquiv_circleClass_id, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- On the circle, the elements of the fundamental group representing a free loop `γ` are
exactly the elements whose winding number is the degree of `γ`. -/
theorem representsLoop_iff (γ : C(Circle, Circle)) {z : Circle} (g : FundamentalGroup Circle z) :
    FundamentalGroup.RepresentsLoop g γ ↔
      fundamentalGroupEquiv z g = Multiplicative.ofAdd (degree γ) := by
  constructor
  · rintro ⟨q, hq⟩
    rw [← fundamentalGroupEquiv_mulEquivOfPath q g, hq]
    exact fundamentalGroupEquiv_circleClass γ
  · intro h
    let q : Path z (γ 1) := PathConnectedSpace.somePath z (γ 1)
    refine ⟨q, (fundamentalGroupEquiv (γ 1)).injective ?_⟩
    rw [fundamentalGroupEquiv_mulEquivOfPath q g, h]
    exact (fundamentalGroupEquiv_circleClass γ).symm

/-- A continuous injective self-map of the circle has degree `1` or `-1`. -/
theorem degree_eq_one_or_neg_one_of_injective (γ : C(Circle, Circle))
    (hi : Function.Injective γ) : degree γ = 1 ∨ degree γ = -1 := by
  have hbij : Function.Bijective γ :=
    ⟨hi, Circle.surjective_of_continuous_of_injective γ.continuous hi⟩
  let e : Circle ≃ₜ Circle := γ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ hbij)
  have he : (e : C(Circle, Circle)) = γ := by
    ext z
    rfl
  rw [← he]
  exact degree_homeomorph e

end Circle
