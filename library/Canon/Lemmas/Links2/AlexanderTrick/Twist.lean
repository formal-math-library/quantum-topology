import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A twist of the disc

The homeomorphism of the closed unit disc of the complex plane that turns the circle of radius `r`
about the origin by the angle `(1 - r) π`.
-/

open Metric Complex

namespace Published2.AlexanderTrick

/-- A rotation of the complex plane about the origin maps the closed unit disc to itself. -/
private theorem rotate_mem (θ : ℝ) (z : closedBall (0 : ℂ) 1) :
    exp (θ * I) * z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact mem_closedBall_zero_iff.1 z.2

/-- The twist of the closed unit disc of the complex plane that turns the circle of radius `r`
counterclockwise by the angle `(1 - r) π`: the boundary circle is fixed pointwise. -/
noncomputable def twist : Homeomorph.fixing {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  ⟨{ toFun := fun z => ⟨exp (((1 - ‖(z : ℂ)‖) * Real.pi : ℝ) * I) * z, rotate_mem _ z⟩
     invFun := fun z => ⟨exp ((-((1 - ‖(z : ℂ)‖) * Real.pi) : ℝ) * I) * z, rotate_mem _ z⟩
     left_inv := fun z => Subtype.ext <| by
       simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul]
       rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
       simp
     right_inv := fun z => Subtype.ext <| by
       simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul]
       rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
       simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop },
   fun z hz => Subtype.ext <| by
     change exp (((1 - ‖(z : ℂ)‖) * Real.pi : ℝ) * I) * z = z
     rw [show ‖(z : ℂ)‖ = 1 from hz]
     simp⟩

/-- The twist moves the point `1 / 2` to `i / 2`. -/
theorem twist_half {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 1 / 2) : (twist.1 z : ℂ) = I / 2 := by
  change exp (((1 - ‖(z : ℂ)‖) * Real.pi : ℝ) * I) * z = I / 2
  rw [hz, show (1 - ‖(1 / 2 : ℂ)‖) * Real.pi = Real.pi / 2 by norm_num; ring, ofReal_div,
    ofReal_ofNat, exp_pi_div_two_mul_I]
  ring

/-- The inverse of the twist moves the point `1 / 2` to `-i / 2`. -/
theorem twist_inv_half {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 1 / 2) :
    ((twist⁻¹).1 z : ℂ) = -I / 2 := by
  change exp ((-((1 - ‖(z : ℂ)‖) * Real.pi) : ℝ) * I) * z = -I / 2
  rw [hz, show -((1 - ‖(1 / 2 : ℂ)‖) * Real.pi) = -(Real.pi / 2) by norm_num; ring, ofReal_neg,
    ofReal_div, ofReal_ofNat, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  ring

end Published2.AlexanderTrick
