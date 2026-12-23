/-
The product of the legs of the copairing of a Habiro Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Copairing

/-!
# The product of the legs of the copairing

The copairing of a Habiro Hopf algebra is made from the coproduct of the ribbon element, and as well
from that of its inverse with the antipode on one leg.  So its legs multiply to the square of the
ribbon element, and with the antipode on the left leg to the square of the inverse.

## Main results

* `StatementNotions.HabiroHopfObj.copairing_eq_antipode`: the copairing made from the inverse of the
  ribbon element.
* `StatementNotions.HabiroHopfObj.copairing_mul`, `copairing_antipode_mul`: the products of the legs.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonCopairing
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A product whose factors are multiplied from the outside. -/
theorem tensorHom_mulL_mulR_mul [MonObj X] (p q : 𝟙_ C ⟶ X) :
    (mulL p ⊗ₘ mulR q) ≫ μ[X] = μ[X] ≫ mulL p ≫ mulR q := by
  rw [tensorHom_def, Category.assoc, whiskerLeft_mulR_mul, ← Category.assoc, mulL_whiskerRight_mul,
    Category.assoc]

namespace HabiroHopfObj

variable [BraidedCategory C] (A : HabiroHopfObj X)

/-- The copairing made from the inverse of the ribbon element. -/
theorem copairing_eq_antipode : letI := A.hopf
    A.copairing = A.ribbonInv ≫ Δ[X] ≫ X ◁ 𝒮[X] ≫ (mulL A.ribbon ⊗ₘ mulR A.ribbon) :=
  letI := A.hopf
  (eq_antipode_form A.mulL_ribbon A.pmul_ribbon A.pmul_ribbonInv A.ribbon_counit A.ribbon_antipode
    A.copairing_eq A.copairing_comul).symm

/-- The legs of the copairing multiply to the square of the ribbon element. -/
theorem copairing_mul : letI := A.hopf
    A.copairing ≫ μ[X] = (λ_ (𝟙_ C)).inv ≫ (A.ribbon ⊗ₘ A.ribbon) ≫ μ[X] := by
  let := A.hopf
  have h : A.ribbonInv ≫ ε[X] = 𝟙 (𝟙_ C) := inverse_counit A.pmul_ribbonInv A.ribbon_counit
  calc _ = A.ribbonInv ≫ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ≫ mulL A.ribbon ≫ mulR A.ribbon := by
        rw [copairing_eq_antipode]
        simp only [Category.assoc, tensorHom_mulL_mulR_mul]
    _ = pmul A.ribbon A.ribbon := by
        rw [HopfObj.antipode_right, Category.assoc, reassoc_of% h, one_comp_mulL_assoc, comp_mulR]

/-- With the antipode on the left leg, the legs of the copairing multiply to the square of the
inverse of the ribbon element. -/
theorem copairing_antipode_mul : letI := A.hopf
    A.copairing ≫ 𝒮[X] ▷ X ≫ μ[X] = (λ_ (𝟙_ C)).inv ≫ (A.ribbonInv ⊗ₘ A.ribbonInv) ≫ μ[X] := by
  let := A.hopf
  have h : mulL A.ribbonInv ≫ 𝒮[X] = 𝒮[X] ≫ mulL A.ribbonInv := A.ribbonIso_antipode
  calc _ = A.ribbon ≫ Δ[X] ≫ (mulL A.ribbonInv ⊗ₘ mulR A.ribbonInv) ≫ 𝒮[X] ▷ X ≫ μ[X] := by
        rw [A.copairing_eq]
        simp only [Category.assoc, mulL, mulR]
    _ = A.ribbon ≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ≫ mulL A.ribbonInv ≫ mulR A.ribbonInv := by
        simp only [Category.assoc, ← tensorHom_mulL_mulR_mul]
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h,
          Category.comp_id, Category.id_comp]
    _ = pmul A.ribbonInv A.ribbonInv := by
        rw [HopfObj.antipode_left, Category.assoc, reassoc_of% A.ribbon_counit, one_comp_mulL_assoc,
          comp_mulR]

end HabiroHopfObj

end StatementNotions
