/-
The trivial scaling of a variety without a bracket.
-/
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# The trivial scaling

When the bracket is zero, `ℂ^×` may act trivially.

## Main definitions

* `FurtherTheorems.MooreTachikawa.trivialScaling`: the trivial scaling.
-/

noncomputable section

open PoissonPlane (zeroBracket)

namespace FurtherTheorems.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A]

variable (A) in
/-- The trivial scaling of a variety with the bracket zero. -/
def trivialScaling : Scaling (zeroBracket ℂ A) where
  coaction := RightComodule.trivialAlgebra ℂ (LaurentPolynomial ℂ) A
  coact_one := rfl
  coact_mul a b := by simp
  scale_bracket t a b := by simp [PoissonPlane.zeroBracket_apply]

theorem trivialScaling_act (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (a : A) :
    (trivialScaling A).act t a = a := by
  rw [Scaling.act_apply]
  simp [trivialScaling, RightComodule.formAction_apply]

end FurtherTheorems.MooreTachikawa

end
