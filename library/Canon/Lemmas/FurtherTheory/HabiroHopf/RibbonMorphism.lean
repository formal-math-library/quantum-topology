/-
The ribbon morphism of a Habiro Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.RibbonCopairing
import Canon.StatementNotions.HabiroHopf

/-!
# The ribbon morphism of a Habiro Hopf algebra

Multiplication by the inverse of the ribbon element is an automorphism, the ribbon morphism.

## Main definitions

* `StatementNotions.HabiroHopfObj.ribbonIso A`: the ribbon morphism.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonCopairing
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

section

variable [MonObj X] (u : 𝟙_ C ⟶ X)

/-- Multiplication by an element, applied to the unit. -/
@[reassoc]
theorem one_comp_mulL : η[X] ≫ mulL u = u := by
  rw [comp_mulL, pmul_one]

/-- Multiplication by an element from the left is linear for multiplication from the right. -/
theorem mulL_whiskerRight_mul : mulL u ▷ X ≫ μ[X] = μ[X] ≫ mulL u := by
  calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [mulL]
        monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ (X ⊗ X) ≫ X ◁ μ[X]) ≫ μ[X] := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, mulL]
        monoidal

/-- Multiplication by an element from the right is linear for multiplication from the left. -/
theorem whiskerLeft_mulR_mul : X ◁ mulR u ≫ μ[X] = μ[X] ≫ mulR u := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [mulR]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ u ≫ μ[X] ▷ X) ≫ μ[X] := by
        rw [m]
        monoidal
    _ = _ := by
        rw [whisker_exchange, mulR]
        monoidal

end

namespace HabiroHopfObj

variable [BraidedCategory C] (A : HabiroHopfObj X)

/-- The ribbon element is central. -/
theorem mulL_ribbon : letI := A.hopf; mulL A.ribbon = mulR A.ribbon :=
  A.ribbon_central

/-- The inverse of the ribbon element is central. -/
theorem mulL_ribbonInv : letI := A.hopf; mulL A.ribbonInv = mulR A.ribbonInv :=
  letI := A.hopf
  central_inverse A.ribbon_central A.ribbon_ribbonInv

/-- The ribbon element times its inverse. -/
theorem pmul_ribbon : letI := A.hopf; pmul A.ribbon A.ribbonInv = η[X] :=
  A.ribbon_ribbonInv

/-- The ribbon element times its inverse, in the other order. -/
theorem pmul_ribbonInv : letI := A.hopf; pmul A.ribbonInv A.ribbon = η[X] := by
  let := A.hopf
  rw [← comp_mulL, mulL_ribbonInv, comp_mulR, pmul_ribbon]

/-- The ribbon morphism of a Habiro Hopf algebra: multiplication by the inverse ribbon element. -/
@[simps]
def ribbonIso : letI := A.hopf; X ≅ X :=
  letI := A.hopf
  { hom := mulL A.ribbonInv
    inv := mulL A.ribbon
    hom_inv_id := by rw [mulL_mulL, pmul_ribbon, one_mulL]
    inv_hom_id := by rw [mulL_mulL, pmul_ribbonInv, one_mulL] }

end HabiroHopfObj

end StatementNotions
