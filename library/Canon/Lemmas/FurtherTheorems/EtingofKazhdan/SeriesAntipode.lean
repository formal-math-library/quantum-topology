/-
The antipode of a formal deformation of a Hopf monoid.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.FusionAntipode
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Series

/-!
# Formal deformations of Hopf monoids

A bimonoid in the category of formal series whose constant terms are the structure maps of a Hopf
monoid is a Hopf monoid.  Its antipode has the given one as constant term, so it is invertible if
that one is.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Series.IsDeformation`: the constant terms of the structure maps are
  given.
* `FurtherTheorems.EtingofKazhdan.Series.IsDeformation.hopfObj`: the Hopf monoid.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan.Series

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The structure maps of `A` have given maps as constant terms. -/
structure IsDeformation (A : Series C) [MonObj A] [ComonObj A] [MonObj A.obj] [ComonObj A.obj] :
    Prop where
  one : (η[A] : 𝟙_ _ ⟶ A).coeff 0 = η[A.obj]
  mul : (μ[A] : A ⊗ A ⟶ A).coeff 0 = μ[A.obj]
  counit : (ε[A] : A ⟶ 𝟙_ _).coeff 0 = ε[A.obj]
  comul : (Δ[A] : A ⟶ A ⊗ A).coeff 0 = Δ[A.obj]

namespace IsDeformation

/-- The constant term of a fusion map. -/
theorem coeff_fusion {A : Series C} [MonObj A] [ComonObj A] [MonObj A.obj] [ComonObj A.obj]
    (H : IsDeformation A) (f : A ⟶ A) : (fusion f).coeff 0 = fusion (f.coeff 0) := by
  have h : (α_ A A A).hom.coeff 0 = (α_ A.obj A.obj A.obj).hom :=
    coeff_const_zero (X := (A ⊗ A) ⊗ A) (Y := A ⊗ A ⊗ A) _
  simp only [fusion, coeff_comp_zero, coeff_whiskerLeft, coeff_whiskerRight, H.mul, H.comul, h]

variable [SymmetricCategory C] {A : Series C} [BimonObj A] [HopfObj A.obj] (H : IsDeformation A)

include H in
/-- The fusion map of a deformed Hopf monoid is invertible. -/
theorem isIso_fusion : IsIso (fusion (𝟙 A)) := by
  have h : IsIso (fusion (𝟙 A.obj)) := isIso_shear (Mod.regular A.obj).X
  have : IsIso ((fusion (𝟙 A)).coeff 0) := by
    rw [H.coeff_fusion, coeff_id_zero]
    exact h
  exact isIso_of_coeff_zero _

/-- A deformed Hopf monoid is a Hopf monoid. -/
@[instance_reducible]
def hopfObj : HopfObj A :=
  have := H.isIso_fusion
  { antipode := fusionAntipode
    antipode_left := fusionAntipode_left
    antipode_right := fusionAntipode_right }

/-- The constant term of the antipode of a deformed Hopf monoid. -/
theorem coeff_antipode :
    letI := H.hopfObj
    (𝒮[A] : A ⟶ A).coeff 0 = 𝒮[A.obj] := by
  have := H.isIso_fusion
  have h : IsIso (fusion (𝟙 A.obj)) := isIso_shear (Mod.regular A.obj).X
  have h₁ : fusion (𝟙 A.obj) ≫ fusion ((fusionAntipode : A ⟶ A).coeff 0) = 𝟙 _ := by
    rw [← coeff_id_zero, ← H.coeff_fusion, ← H.coeff_fusion, ← coeff_comp_zero, ← inv_fusion,
      IsIso.hom_inv_id]
    exact coeff_id_zero (A ⊗ A)
  have h₂ : fusion (𝟙 A.obj) ≫ fusion 𝒮[A.obj] = 𝟙 _ := by
    rw [fusion_comp_fusion, tensorHom_id, HopfObj.antipode_left, fusion_one]
  exact fusion_injective ((cancel_epi _).1 (h₁.trans h₂.symm))

/-- The antipode of a deformed Hopf monoid is invertible if the given one is. -/
theorem isIso_antipode [IsIso 𝒮[A.obj]] :
    letI := H.hopfObj
    IsIso (𝒮[A] : A ⟶ A) := by
  let := H.hopfObj
  have : IsIso ((𝒮[A] : A ⟶ A).coeff 0) := by
    rw [H.coeff_antipode]
    infer_instance
  exact isIso_of_coeff_zero _

end IsDeformation

end FurtherTheorems.EtingofKazhdan.Series
