/-
The 3-cocycle of a pointed fusion theory with values in the circle.
-/
import Canon.Lemmas.LatticeConjectures.Pointed.Group
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The phases of a pointed fusion theory

The F-symbols of a pointed fusion theory have absolute value one. This file reads the cocycle
`LatticeConjectures.Pointed.cocycle` as a function `assocPhase T` with values in the group
`Circle`, and restates its laws there: the 3-cocycle equation and the normalisation.
-/

namespace LatticeConjectures.Pointed

universe u

variable {M : Type u} [Fintype M] [DecidableEq M]

/-- The cocycle of a pointed fusion theory as a phase: the point of the circle with the same
argument. In a pointed theory it is the cocycle, whose values have absolute value one. -/
noncomputable def assocPhase (T : FusionTheory M) [Mul M] (a b c : M) : Circle :=
  Circle.exp (Complex.arg (cocycle T a b c))

variable {T : FusionTheory M} [Group M]
variable (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- The phase is the cocycle. -/
theorem coe_assocPhase (a b c : M) : (assocPhase T a b c : ℂ) = cocycle T a b c := by
  have h := Complex.norm_mul_exp_arg_mul_I (cocycle T a b c)
  rwa [norm_cocycle hV, Complex.ofReal_one, one_mul] at h

/-- The complex conjugate of the cocycle is the inverse phase. -/
theorem coe_inv_assocPhase (a b c : M) :
    (((assocPhase T a b c)⁻¹ : Circle) : ℂ) = star (cocycle T a b c) := by
  rw [Circle.coe_inv_eq_conj, coe_assocPhase hV]
  rfl

/-- The phases satisfy the 3-cocycle equation. -/
theorem assocPhase_pentagon (x y z w : M) :
    assocPhase T (x * y) z w * assocPhase T x y (z * w) =
      assocPhase T x y z * assocPhase T x (y * z) w * assocPhase T y z w := by
  apply Circle.ext
  simp only [Circle.coe_mul, coe_assocPhase hV]
  exact cocycle_pentagon hV x y z w

/-- The phase is one when its first argument is the unit. -/
theorem assocPhase_one_left (a b : M) : assocPhase T 1 a b = 1 := by
  apply Circle.ext
  rw [coe_assocPhase hV, cocycle_one_left hV, Circle.coe_one]

/-- The phase is one when its middle argument is the unit. -/
theorem assocPhase_one_middle (a b : M) : assocPhase T a 1 b = 1 := by
  apply Circle.ext
  rw [coe_assocPhase hV, cocycle_one_middle hV, Circle.coe_one]

/-- The phase is one when its last argument is the unit. -/
theorem assocPhase_one_right (a b : M) : assocPhase T a b 1 = 1 := by
  apply Circle.ext
  rw [coe_assocPhase hV, cocycle_one_right hV, Circle.coe_one]

end LatticeConjectures.Pointed
