/-
The ribbon element of a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.RibbonElement
import Canon.Lemmas.HandleCalculus.BPHopf.Cocommutative

/-!
# The copairing and the ribbon element of a BP Hopf algebra

The copairing of a BP Hopf algebra is a Hopf copairing, for which the image of the unit under the
inverse ribbon morphism is a ribbon element.

## Main results

* `HandleCalculus.BP.isHopfCopairing`, `HandleCalculus.BP.isRibbonElement`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The copairing of a BP Hopf algebra is a Hopf copairing. -/
theorem isHopfCopairing : letI := H.hopf
    IsHopfCopairing H.copairing := by
  let := H.hopf
  refine ⟨?_, copairing_comul' H, copairing_counit_left H, copairing_counit_right H⟩
  refine H.copairing_comul.trans ?_
  rw [BPHopfObj.insertCopairing, Category.assoc]

omit [BraidedCategory C] in
/-- Multiplication by the image of the unit under a morphism that is linear on both sides is that
morphism. -/
theorem one_comp_mul {A : C} [MonObj A] {r : A ⟶ A} (h : r ▷ A ≫ μ[A] = μ[A] ≫ r)
    (h' : A ◁ r ≫ μ[A] = μ[A] ≫ r) :
    (λ_ A).inv ≫ (η[A] ≫ r) ▷ A ≫ μ[A] = r ∧ (ρ_ A).inv ≫ A ◁ (η[A] ≫ r) ≫ μ[A] = r := by
  constructor
  · rw [comp_whiskerRight, Category.assoc, h, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  · rw [whiskerLeft_comp, Category.assoc, h', MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- The product of two elements, the first of which multiplies as an endomorphism. -/
theorem elem_mul {A : C} [MonObj A] {a b : 𝟙_ C ⟶ A} {r : A ⟶ A}
    (h : (λ_ A).inv ≫ a ▷ A ≫ μ[A] = r) : (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ μ[A] = b ≫ r := by
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, h]

/-- The image of the unit under the inverse ribbon morphism is a ribbon element. -/
theorem isRibbonElement : letI := H.hopf
    IsRibbonElement H.copairing (η[X] ≫ H.ribbon.inv) (η[X] ≫ H.ribbon.hom) := by
  let := H.hopf
  have hv := one_comp_mul H.ribbon_mul (mul_ribbon' H)
  have hl : X ◁ H.ribbon.inv ≫ μ[X] = μ[X] ≫ H.ribbon.inv := by
    rw [← cancel_epi (X ◁ H.ribbon.hom), whiskerLeft_hom_inv_assoc, reassoc_of% (mul_ribbon' H),
      Iso.hom_inv_id, Category.comp_id]
  have hi := one_comp_mul (ribbonInv_mul H) hl
  refine ⟨hi.1.trans hi.2.symm, ?_, ?_, ?_, ?_, ?_, (isHopfCopairing H).1⟩
  · rw [elem_mul hi.1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [elem_mul hv.1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have h : H.ribbon.inv ≫ ε[X] = ε[X] := (Iso.inv_comp_eq _).2 H.ribbon_counit.symm
    rw [Category.assoc, h, BimonObj.one_counit]
  · rw [Category.assoc, ribbonInv_antipode H, HopfObj.one_antipode_assoc]
  · rw [hv.1, hv.2, Category.assoc]
    exact H.copairing_eq

end HandleCalculus.BP
