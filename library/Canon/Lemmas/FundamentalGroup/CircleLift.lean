/-
Loops that run once around the image of a circle, with any parametrization.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop

/-!
# Loops that run once around a closed curve

Let `κ` be a closed curve of a space, a continuous map from the unit circle, and let a loop `γ`
be the image under `κ` of a loop `t ↦ exp (Γ t)` of the circle, for a continuous angle function
`Γ` on the unit interval.  If the angle increases by `2π` in total, the class of `γ` represents
the closed curve `κ`; if it decreases by `2π`, the inverse of the class of `γ` does.  No
condition on the parametrization is needed: the loop may run back and forth.

## Main statements

* `FundamentalGroup.representsLoop_of_lift`: the statement above.
-/

open unitInterval

namespace FundamentalGroup

/-- **A loop once around a closed curve represents it.**  Let the loop `γ` be the image under a
circle map `κ` of the loop `t ↦ exp (Γ t)` of the circle, with `Γ` a continuous real function on
the unit interval.  If `Γ 1 = Γ 0 + 2π`, the class of `γ` represents the free loop `κ`; if
`Γ 1 = Γ 0 - 2π`, the inverse of the class of `γ` represents `κ`. -/
theorem representsLoop_of_lift {X : Type*} [TopologicalSpace X] (κ : C(Circle, X)) (Γ : C(I, ℝ))
    {y : X} (γ : Path y y) (hγ : ∀ t, γ t = κ (Circle.exp (Γ t))) :
    (Γ 1 = Γ 0 + 2 * Real.pi → RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk γ)) κ) ∧
      (Γ 1 = Γ 0 - 2 * Real.pi →
        RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ κ) := by
  have hy : y = κ (Circle.exp (Γ 0)) := by rw [← hγ 0, γ.source]
  subst hy
  have key : ∀ ε : ℤ, Γ 1 = Γ 0 + ε * (2 * Real.pi) → ε * ε = 1 →
      RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk γ) ^ ε) κ := by
    intro ε hΓ hε
    have hΓ1 : Circle.exp (Γ 1) = Circle.exp (Γ 0) := by
      rw [hΓ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    let s : Path (Circle.exp (Γ 0)) (Circle.exp (Γ 0)) :=
      { toFun := fun t => Circle.exp (Γ t)
        continuous_toFun := Circle.exp.continuous.comp Γ.continuous
        source' := rfl
        target' := hΓ1 }
    have hγs : γ = s.map κ.continuous := Path.ext (funext fun t => hγ t)
    have hs : Circle.fundamentalGroupEquiv (Circle.exp (Γ 0))
        (fromPath (Path.Homotopic.Quotient.mk s)) = Multiplicative.ofAdd ε :=
      (Circle.fundamentalGroupEquiv_apply_eq_iff s Γ (fun t => rfl) ε).2 hΓ
    have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk s) ^ ε)
        (ContinuousMap.id Circle) := by
      rw [Circle.representsLoop_iff, map_zpow, hs, Circle.degree_id, ← ofAdd_zsmul, smul_eq_mul,
        hε]
    have h := hrep.map κ
    rw [map_zpow] at h
    rw [hγs]
    exact h
  constructor
  · intro h
    have h1 := key 1 (by rw [h]; push_cast; ring) (by norm_num)
    rwa [zpow_one] at h1
  · intro h
    have h1 := key (-1) (by rw [h]; push_cast; ring) (by norm_num)
    rwa [zpow_neg_one] at h1

end FundamentalGroup
