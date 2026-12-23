/-
Deformed bimonoids carried along isomorphisms.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesAntipode
import Canon.Lemmas.Quantization.BimonQUE

/-!
# Deformed bimonoids carried along isomorphisms

A deformation of a bimonoid with formal series as structure maps may be carried along an isomorphism
of bimonoids.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Series.bimonObjOfIso`: the deformation.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace FurtherTheorems.EtingofKazhdan.Series

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The tensor product of two constant series is constant. -/
theorem const_tensorHom_const {X Y X' Y' : Series C} (f : X.obj ⟶ Y.obj) (g : X'.obj ⟶ Y'.obj) :
    (const f : X ⟶ Y) ⊗ₘ (const g : X' ⟶ Y') = (const (f ⊗ₘ g) : X ⊗ X' ⟶ Y ⊗ Y') := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, const_whiskerRight,
    whiskerLeft_const]
  exact const_comp_const _ _

variable [SymmetricCategory C] {A : Series C} [BimonObj A] {B : C} (e : B ≅ A.obj)

/-- A bimonoid in the category of formal series carried along an isomorphism of the object. -/
@[instance_reducible]
def bimonObjOfIso : BimonObj (⟨B⟩ : Series C) :=
  BimonObj.ofIso (constIso e.symm : A ≅ ⟨B⟩)

/-- The comultiplication carried along an isomorphism. -/
theorem comul_bimonObjOfIso :
    letI := bimonObjOfIso e
    Δ[(⟨B⟩ : Series C)] =
      (const e.hom : ⟨B⟩ ⟶ A) ≫ Δ[A] ≫ (const (e.inv ⊗ₘ e.inv) : A ⊗ A ⟶ _) := by
  rw [← const_tensorHom_const]
  rfl

/-- A deformation of a bimonoid carried along an isomorphism of bimonoids. -/
theorem IsDeformation.ofIso [BimonObj A.obj] [BimonObj B] (H : IsDeformation A)
    [IsBimonHom e.hom] :
    letI := bimonObjOfIso e
    IsDeformation (⟨B⟩ : Series C) := by
  let _ := bimonObjOfIso e
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (η[A] ≫ const e.inv).coeff 0 = _
    rw [coeff_comp_const, H.one, Iso.comp_inv_eq, IsMonHom.one_hom]
  · change (((const e.hom : ⟨B⟩ ⟶ A) ⊗ₘ (const e.hom : ⟨B⟩ ⟶ A)) ≫ μ[A] ≫ const e.inv).coeff 0 = _
    rw [const_tensorHom_const]
    refine (coeff_const_comp _ _ 0).trans ((congrArg (_ ≫ ·) (coeff_comp_const μ[A] _ 0)).trans ?_)
    rw [H.mul, ← IsMonHom.mul_hom_assoc, Iso.hom_inv_id, Category.comp_id]
  · change ((const e.hom : ⟨B⟩ ⟶ A) ≫ ε[A]).coeff 0 = _
    rw [coeff_const_comp, H.counit, IsComonHom.hom_counit]
  · rw [comul_bimonObjOfIso]
    refine (coeff_const_comp _ _ 0).trans ((congrArg (_ ≫ ·) (coeff_comp_const Δ[A] _ 0)).trans ?_)
    rw [H.comul, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]

/-- The failure of cocommutativity carried along an isomorphism. -/
theorem coeff_comul_sub_bimonObjOfIso (n : ℕ) :
    letI := bimonObjOfIso e
    (Δ[(⟨B⟩ : Series C)] ≫ (β_ _ _).hom - Δ[(⟨B⟩ : Series C)]).coeff n =
      e.hom ≫ (Δ[A] ≫ (β_ A A).hom - Δ[A]).coeff n ≫ (e.inv ⊗ₘ e.inv) := by
  let _ := bimonObjOfIso e
  have h : Δ[(⟨B⟩ : Series C)] ≫ (β_ _ _).hom - Δ[(⟨B⟩ : Series C)] =
      (const e.hom : ⟨B⟩ ⟶ A) ≫ (Δ[A] ≫ (β_ A A).hom - Δ[A]) ≫
        (const (e.inv ⊗ₘ e.inv) : A ⊗ A ⟶ ⟨B⟩ ⊗ ⟨B⟩) := by
    rw [comul_bimonObjOfIso, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      Category.assoc, Category.assoc, ← const_tensorHom_const, BraidedCategory.braiding_naturality]
  rw [h]
  exact (coeff_const_comp _ _ n).trans (congrArg (_ ≫ ·) (coeff_comp_const _ _ n))

end FurtherTheorems.EtingofKazhdan.Series
