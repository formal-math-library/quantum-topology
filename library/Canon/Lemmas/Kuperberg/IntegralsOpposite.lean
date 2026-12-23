/-
The dual Hopf object with its system of integrals, in the opposite category.
-/
import Canon.Kuperberg.HopfObject
import Canon.CategoryTheory.Monoidal.Symmetric.Opposite
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Integrals in the opposite category

Kuperberg halves every computation by the duality between a Hopf object and its dual. Here the
duality is the opposite category: a Hopf object `H` of a symmetric monoidal category `C` gives
the Hopf object `op H` of `Cᵒᵖ`, with product and coproduct exchanged, and a system of integrals
of `H` gives one of `op H`, with integrals and cointegrals exchanged.

* `Kuperberg.opHopfObj H`, `Kuperberg.Integrals.op P`.
* `Kuperberg.Integrals.op_phase`, `Kuperberg.Integrals.op_dualPhase`: the two phase elements
  change places.
-/

open CategoryTheory MonoidalCategory Opposite
open scoped MonObj ComonObj HopfObj

universe v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The dual of a Hopf object, in the opposite category: the product is the coproduct, the
coproduct is the product and the antipode stays. -/
@[instance_reducible]
def opHopfObj (H : C) [HopfObj H] : HopfObj (Opposite.op H) where
  one := (ε : H ⟶ 𝟙_ C).op
  mul := (Δ : H ⟶ H ⊗ H).op
  one_mul := Quiver.Hom.unop_inj (by simp)
  mul_one := Quiver.Hom.unop_inj (by simp)
  mul_assoc := Quiver.Hom.unop_inj (by simp)
  counit := (η : 𝟙_ C ⟶ H).op
  comul := (μ : H ⊗ H ⟶ H).op
  counit_comul := Quiver.Hom.unop_inj (by simp)
  comul_counit := Quiver.Hom.unop_inj (by simp)
  comul_assoc := Quiver.Hom.unop_inj (by simp)
  mul_comul := Quiver.Hom.unop_inj (by simp)
  one_comul := Quiver.Hom.unop_inj (by simp [MonObj.tensorObj.one_def]; rfl)
  mul_counit := Quiver.Hom.unop_inj (by simp [MonObj.tensorObj.one_def])
  one_counit := Quiver.Hom.unop_inj (by simp)
  antipode := (𝒮 : H ⟶ H).op
  antipode_left := Quiver.Hom.unop_inj (by simp)
  antipode_right := Quiver.Hom.unop_inj (by simp)

attribute [local instance] opHopfObj

section Structure

variable (H : C) [HopfObj H]

/-- The product of the dual Hopf object is the coproduct. -/
theorem op_mul : μ[Opposite.op H] = (Δ : H ⟶ H ⊗ H).op := rfl

/-- The unit of the dual Hopf object is the counit. -/
theorem op_one : η[Opposite.op H] = (ε : H ⟶ 𝟙_ C).op := rfl

/-- The coproduct of the dual Hopf object is the product. -/
theorem op_comul : Δ[Opposite.op H] = (μ : H ⊗ H ⟶ H).op := rfl

/-- The counit of the dual Hopf object is the unit. -/
theorem op_counit : ε[Opposite.op H] = (η : 𝟙_ C ⟶ H).op := rfl

end Structure

namespace Integrals

variable {H : C} [HopfObj H] (P : Integrals H)

/-- The dual system of integrals: the right integral is the right cointegral, and so on. -/
def op : Integrals (Opposite.op H) where
  rightIntegral := P.rightCointegral.op
  leftIntegral := P.leftCointegral.op
  rightCointegral := P.rightIntegral.op
  leftCointegral := P.leftIntegral.op
  comul_rightIntegral := Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.rightCointegral_mul)
  comul_leftIntegral := Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.leftCointegral_mul)
  rightCointegral_mul := Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.comul_rightIntegral)
  leftCointegral_mul := Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.comul_leftIntegral)
  rightCointegral_rightIntegral :=
    Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.rightCointegral_rightIntegral)
  leftCointegral_rightIntegral :=
    Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.rightCointegral_leftIntegral)
  rightCointegral_leftIntegral :=
    Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using P.leftCointegral_rightIntegral)

/-- The phase element of the dual system is the dual phase element. -/
theorem op_phase : P.op.phase = P.dualPhase.op := by
  apply Quiver.Hom.unop_inj
  simp [phase, dualPhase, op, op_comul]

/-- The dual phase element of the dual system is the phase element. -/
theorem op_dualPhase : P.op.dualPhase = P.phase.op := by
  apply Quiver.Hom.unop_inj
  simp [phase, dualPhase, op, op_mul]

end Integrals

end Kuperberg
