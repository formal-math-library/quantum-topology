/-
The winding numbers of a circle-valued function on the first homology.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.FundamentalGroup.FreeLoop
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Winding numbers on the first homology

A continuous map `u` of a space to `ℝ / p` gives a homomorphism of the abelianised fundamental
group to `ℤ`; on the class of a closed curve it is the increase of a lift of `u` round the curve,
in multiples of `p`.

## Main results

* `FundamentalGroup.addCircleWindingHom`: the homomorphism.
* `FundamentalGroup.liftIncrease_eq_mul_addCircleWindingHom`: its value on a closed curve.
-/

open scoped unitInterval

noncomputable section

namespace FundamentalGroup

variable {p : ℝ} [hp : Fact (0 < p)] {X : Type*} [TopologicalSpace X]

/-- The winding numbers of a map to the circle, as a homomorphism of the first homology. -/
def addCircleWindingHom (x₀ : X) (u : C(X, AddCircle p)) :
    Additive (Abelianization (FundamentalGroup X x₀)) →+ ℤ :=
  MonoidHom.toAdditiveLeft (Abelianization.lift
    ((AddCircle.fundamentalGroupEquiv p (u x₀)).toMonoidHom.comp (map u x₀)))

/-- On the class of a loop the homomorphism is the winding number of its image in the circle. -/
theorem addCircleWindingHom_of (x₀ : X) (u : C(X, AddCircle p)) (g : FundamentalGroup X x₀) :
    addCircleWindingHom x₀ u (Additive.ofMul (Abelianization.of g)) =
      Multiplicative.toAdd (AddCircle.fundamentalGroupEquiv p (u x₀) (map u x₀ g)) :=
  rfl

/-- Round a closed curve a lift increases by the winding number of its class. -/
theorem liftIncrease_eq_mul_addCircleWindingHom {x₀ : X} (u : C(X, AddCircle p))
    {g : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    AddCircle.liftIncrease (fun t => u (γ (Circle.exp t))) 0 (2 * Real.pi) =
      addCircleWindingHom x₀ u (Additive.ofMul (Abelianization.of g)) * p := by
  obtain ⟨q, hq⟩ := h
  set k := addCircleWindingHom x₀ u (Additive.ofMul (Abelianization.of g)) with hk
  have hmap : AddCircle.fundamentalGroupEquiv p (u (γ 1))
      (map u (γ 1) (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)))) =
        Multiplicative.ofAdd k := by
    rw [← hq, map_fundamentalGroupMulEquivOfPath, AddCircle.fundamentalGroupEquiv_mulEquivOfPath,
      hk, addCircleWindingHom_of]
    rfl
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ, hθ, hθu⟩ := AddCircle.exists_lift_uIcc (p := p) (a := 0) (b := 2 * Real.pi)
    (Φ := fun t => u (γ (Circle.exp t))) (by fun_prop)
  rw [AddCircle.liftIncrease_eq hθ (c := 0) fun t ht => by rw [hθu t ht, add_zero]]
  have hI : ∀ s : I, 2 * Real.pi * (s : ℝ) ∈ Set.uIcc 0 (2 * Real.pi) := fun s => by
    rw [Set.uIcc_of_le hpi]
    exact ⟨mul_nonneg hpi s.2.1, mul_le_of_le_one_right hpi s.2.2⟩
  let Γ : C(I, ℝ) := ⟨fun s => θ (2 * Real.pi * s),
    hθ.comp_continuous (by fun_prop) hI⟩
  have := (AddCircle.fundamentalGroupEquiv_apply_eq_iff p ((circleLoop γ).map u.continuous) Γ
    (fun s => hθu _ (hI s)) k).1 hmap
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero] at this
  rw [this]
  ring

end FundamentalGroup
