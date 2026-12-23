/-
Loops whose powers are null-homotopic, and maps to a loop whose powers lift.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Topology.CirclePower

/-!
# Powers and null-homotopy

Two criteria for a composite through the circle to be null-homotopic. A loop whose precomposite
with a power map `z ↦ z ^ q`, `q ≠ 0`, is null-homotopic is null-homotopic when the fundamental
group of the target has no torsion. A map to the circle with a nonzero power that lifts to the
real line takes, up to homotopy, finitely many values, so its composite with every map of the
circle to a path connected space is null-homotopic.

## Main results

* `FundamentalGroup.nullhomotopic_of_comp_zpowMap`
* `Circle.nullhomotopic_comp_of_zpow_eq_exp`
-/

noncomputable section

open Topology unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A loop with a null-homotopic power is null-homotopic in a space whose group has no torsion. -/
theorem nullhomotopic_of_comp_zpowMap
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1) {q : ℤ} (hq : q ≠ 0)
    {γ : C(Circle, X)} (h : (γ.comp (Circle.zpowMap q)).Nullhomotopic) : γ.Nullhomotopic := by
  set w := Circle.zpowMap q 1 with hw
  set c : FundamentalGroup Circle 1 :=
    fromPath (Path.Homotopic.Quotient.mk (circleLoop (ContinuousMap.id Circle))) with hc
  have hc1 : Circle.fundamentalGroupEquiv 1 c = Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun _ => rfl) 1).2 (by simp)
  set α := (Circle.fundamentalGroupEquiv w).symm (Multiplicative.ofAdd 1) with hα
  have hβ : map (Circle.zpowMap q) 1 c = α ^ q := by
    apply (Circle.fundamentalGroupEquiv w).injective
    rw [map_zpow, hα, MulEquiv.apply_symm_apply]
    exact (Circle.fundamentalGroupEquiv_map_zpow q 1 c).trans
      (by rw [hc1])
  have h1 : map γ w α ^ q = 1 := by
    rw [← map_zpow, ← hβ]
    refine (map_comp_apply γ (Circle.zpowMap q) 1 c).symm.trans ?_
    exact Quotient.sound ((circleLoop_homotopic_refl_iff _).2 h)
  have h2 : map γ w α = 1 := htf _ _ (isOfFinOrder_iff_zpow_eq_one.2 ⟨q, hq, h1⟩)
  have h3 : ∀ g : FundamentalGroup Circle w, map γ w g = 1 := fun g => by
    have hg : g = α ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv w g) := by
      apply (Circle.fundamentalGroupEquiv w).injective
      rw [map_zpow, hα, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_one, Int.cast_eq,
        ofAdd_toAdd]
    rw [hg, map_zpow, h2, one_zpow]
  have h4 : ∀ g : FundamentalGroup Circle 1, map γ 1 g = 1 := by
    have hw1 : w = 1 := one_zpow q
    rw [← hw1]
    exact h3
  exact (circleLoop_homotopic_refl_iff γ).1
    (Quotient.exact (h4 c))

end FundamentalGroup

namespace Circle

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- A map to the circle with a nonzero power that lifts to the line is killed by every map of the
circle to a path connected space. -/
theorem nullhomotopic_comp_of_zpow_eq_exp [PathConnectedSpace X] (h : C(A, Circle)) {k : ℤ}
    (hk : k ≠ 0) (L : C(A, ℝ)) (hL : ∀ a, h a ^ k = Circle.exp (L a)) (g : C(Circle, X)) :
    (g.comp h).Nullhomotopic := by
  let Z : Set Circle := {z | z ^ k = 1}
  have hfin : Finite Z := by
    have := finite_zpow_preimage (Int.natAbs_pos.2 hk) 1
    have hsub : Z ⊆ (fun z : Circle => z ^ (k.natAbs : ℤ)) ⁻¹' {1} := fun z (hz : z ^ k = 1) => by
      rcases Int.natAbs_eq k with h' | h' <;> rw [h'] at hz
      · exact hz
      · rw [zpow_neg, inv_eq_one] at hz
        exact hz
    exact Finite.Set.subset _ hsub
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  let c : C(A, Z) := ⟨fun a => ⟨h a * Circle.exp (-(L a / k)), by
    show (h a * Circle.exp (-(L a / k))) ^ k = 1
    rw [mul_zpow, hL, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, mul_neg,
      mul_div_cancel₀ _ hkR, add_neg_cancel, Circle.exp_zero]⟩, by fun_prop⟩
  have hc : (g.comp h).Homotopic
      (((g.comp ⟨Subtype.val, continuous_subtype_val⟩) : C(Z, X)).comp c) :=
    ⟨⟨⟨fun p => g (h p.2 * Circle.exp (-(L p.2 / k) * (p.1 : ℝ))), by fun_prop⟩,
      fun a => by simp, fun a => by simp [c]⟩⟩
  obtain ⟨y⟩ := ‹PathConnectedSpace X›.nonempty
  have hnull : (g.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)).Nullhomotopic :=
    ⟨y, ⟨⟨⟨fun p => PathConnectedSpace.somePath (g (p.2 : Circle)) y p.1,
      continuous_prod_of_discrete_right.2 fun z =>
        (PathConnectedSpace.somePath (g (z : Circle)) y).continuous⟩,
      fun z => by simp, fun z => by simp⟩⟩⟩
  obtain ⟨y', hy'⟩ := hnull.comp_left c
  exact ⟨y', hc.trans hy'⟩

end Circle
