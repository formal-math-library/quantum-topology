import Canon.Lemmas.LieSuper.RotationKilling
import Canon.LieSuper.ClosedWeightSystem

/-!
# The adjoint representation of the rotation algebra by matrices

In the adjoint representation of the rotation algebra, `ℚ³` with the cross product, a vector acts
on `ℚ³` as the cross product with it. Written in matrices in the standard basis, it is a
representation on a purely even space.
-/

namespace LieSuperalgebraB

namespace Witness

open Matrix

/-- The adjoint representation of the rotation algebra by matrices, in which a vector acts as
the cross product with it, is a representation on a purely even space. -/
theorem isRepresentation_rotation_toMatrix'_crossProduct :
    rotation.IsRepresentation (fun _ : Fin 3 => (0 : ZMod 2))
      ((LinearMap.toMatrix' (R := ℚ) (m := Fin 3) (n := Fin 3)).toLinearMap.comp
        crossProduct) := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases zmod_two_cases i with rfl | rfl
    · intro a b hab
      exact absurd (add_zero _) hab
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, rotation_bracket]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_sub]
        congr 1
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        rw [leibniz_cross x y v]
        abel
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

end Witness

end LieSuperalgebraB
