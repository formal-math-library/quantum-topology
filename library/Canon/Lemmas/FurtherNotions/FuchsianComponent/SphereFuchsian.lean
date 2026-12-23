/-
A Fuchsian group of a sphere with four punctures.
-/
import Canon.Lemmas.FurtherNotions.FuchsianComponent.SphereComponent
import Canon.Lemmas.FurtherNotions.TorusShears

/-!
# A Fuchsian group of a sphere with four punctures

The shears `x` and `y` with rows `(1, 2)`, `(0, 1)` and `(1, 0)`, `(2, 1)` generate the group of a
sphere with three punctures.  The words with an even number of letters `x` form the group of a
double cover, a sphere with four punctures.  It is free on `x * y⁻¹ * x⁻¹`, `x ^ 2` and `y⁻¹`, which
are parabolic, as is their product `(x * y⁻¹) ^ 2`.

## Main results

* `FurtherNotions.SphereFour.doubleCover_injective`: the three words are free.
* `FurtherNotions.SphereFour.sphereHom`: the homomorphism, with its properties.
-/

open Matrix FurtherNotions.FuchsianComponent FurtherNotions.TorusGroup
open scoped MatrixGroups

namespace FurtherNotions.SphereFour

/-- The group of the double cover in the free group on two generators. -/
def doubleCover : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![.of 0 * (.of 1)⁻¹ * (.of 0)⁻¹, .of 0 ^ 2, (.of 1)⁻¹]

/-- The action of the two generators on the two sheets. -/
private def sheets : Fin 2 → Equiv.Perm (FreeGroup (Fin 3) × Bool) :=
  ![{ toFun p := (cond p.2 (.of 1 * p.1) p.1, !p.2)
      invFun p := (cond p.2 p.1 ((.of 1)⁻¹ * p.1), !p.2)
      left_inv p := by rcases p with ⟨g, _ | _⟩ <;> simp
      right_inv p := by rcases p with ⟨g, _ | _⟩ <;> simp },
    { toFun p := (cond p.2 ((.of 1)⁻¹ * (.of 0)⁻¹ * .of 1 * p.1) ((.of 2)⁻¹ * p.1), p.2)
      invFun p := (cond p.2 ((.of 1)⁻¹ * .of 0 * .of 1 * p.1) (.of 2 * p.1), p.2)
      left_inv p := by rcases p with ⟨g, _ | _⟩ <;> simp [mul_assoc]
      right_inv p := by rcases p with ⟨g, _ | _⟩ <;> simp [mul_assoc] }]

/-- The three words are free generators. -/
theorem doubleCover_injective : Function.Injective doubleCover := by
  have key (w g : FreeGroup (Fin 3)) :
      FreeGroup.lift sheets (doubleCover w) (g, false) = (w * g, false) := by
    induction w using FreeGroup.induction_on generalizing g with
    | C1 => simp
    | of i => fin_cases i <;> simp [doubleCover, sheets, pow_two, mul_assoc]
    | inv_of i ih => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, mul_inv_cancel_left]
    | mul x y hx hy => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  have h := key w 1
  rw [hw, map_one, mul_one] at h
  exact (congrArg Prod.fst h).symm

/-- The homomorphism of the group of a sphere with four punctures to `PSL(2, ℂ)` by shears. -/
noncomputable def sphereHom : FreeGroup (Fin 3) →* PSL(2, ℂ) :=
  ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
    (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp ((FreeGroup.lift shearPair).comp doubleCover)

/-- The homomorphism is injective. -/
theorem sphereHom_injective : Function.Injective sphereHom :=
  injective_class (injective_lift_shearPair.comp doubleCover_injective)

/-- The image is discrete. -/
theorem discreteTopology_sphereHom : DiscreteTopology sphereHom.range :=
  Hyperbolic.discreteTopology_range_of_int fun g => ⟨FreeGroup.lift shearPair (doubleCover g), rfl⟩

/-- The image is real. -/
theorem exists_map_eq_sphereHom (g : FreeGroup (Fin 3)) : ∃ M : SL(2, ℝ),
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : PSL(2, ℂ)) = sphereHom g :=
  ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) (FreeGroup.lift shearPair (doubleCover g)),
    congrArg QuotientGroup.mk (Subtype.ext (Matrix.ext fun i j => by simp))⟩

/-- The four punctures are parabolic. -/
theorem hasParabolicCusps_sphereHom : HasParabolicCusps Cusp sphereHom := by
  refine hasParabolicCusps_of_puncture sphereHom_injective fun j => ⟨_, rfl, ?_⟩
  have h1 : FreeGroup.lift shearPair (doubleCover (puncture j)) 0 0 +
      FreeGroup.lift shearPair (doubleCover (puncture j)) 1 1 = 2 := by
    fin_cases j <;> simp [puncture, doubleCover, shearPair] <;> decide
  refine FareySet.IdealTriangulation.isParabolic_of_trace_sq sphereHom_injective
    (by fin_cases j <;> decide : puncture j ≠ 1) rfl ?_
  rw [Matrix.trace_fin_two]
  have h2 := congrArg (fun n : ℤ => (n : ℂ) ^ 2) h1
  simpa using h2.trans (by norm_num)

end FurtherNotions.SphereFour
