import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Complexes of two terms up to isomorphism

A complex that vanishes outside two degrees is isomorphic to the complex
`HomologicalComplex.double` of its two terms; in particular the image under a functor of a
complex of two terms is again one.

* `HomologicalComplex.doubleIso`: a complex with two terms is a `double`.
* `HomologicalComplex.doubleIsoMap`: the image of a `double` under a functor.
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroObject C]
  [HasZeroMorphisms D] [HasZeroObject D]
  {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}

/-- A complex that vanishes outside two degrees `i₀`, `i₁` and whose differential out of
degree `i₁` vanishes is isomorphic to the complex of the two terms with their differential. -/
noncomputable def doubleIso {X₀ X₁ : C} (f : X₀ ⟶ X₁) (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)
    (K : HomologicalComplex C c) (e₀ : X₀ ≅ K.X i₀) (e₁ : X₁ ≅ K.X i₁)
    (comm : e₀.hom ≫ K.d i₀ i₁ = f ≫ e₁.hom)
    (hK : ∀ k, k ≠ i₀ → k ≠ i₁ → IsZero (K.X k)) (hd : ∀ k, c.Rel i₁ k → K.d i₁ k = 0) :
    double f hi₀₁ ≅ K :=
  haveI : ∀ k, IsIso ((mkHomFromDouble hi₀₁ h e₀.hom e₁.hom comm
      (fun k hk => by rw [hd k hk, comp_zero])).f k) := fun k => by
    by_cases h₀ : k = i₀
    · subst h₀
      rw [mkHomFromDouble_f₀]
      infer_instance
    · by_cases h₁ : k = i₁
      · subst h₁
        rw [mkHomFromDouble_f₁]
        infer_instance
      · exact isIso_of_source_target_iso_zero _ (isZero_double_X f hi₀₁ k h₀ h₁).isoZero
          (hK k h₀ h₁).isoZero
  haveI := Hom.isIso_of_components (mkHomFromDouble hi₀₁ h e₀.hom e₁.hom comm
    (fun k hk => by rw [hd k hk, comp_zero]))
  asIso (mkHomFromDouble hi₀₁ h e₀.hom e₁.hom comm (fun k hk => by rw [hd k hk, comp_zero]))

/-- The image under a functor of a complex of two terms is the complex of the two images: more
generally, of any two objects isomorphic to the images, with the corresponding differential. -/
noncomputable def doubleIsoMap (F : C ⥤ D) [F.PreservesZeroMorphisms] {Y₀ Y₁ : C} (g : Y₀ ⟶ Y₁)
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) {X₀ X₁ : D} (f : X₀ ⟶ X₁) (e₀ : X₀ ≅ F.obj Y₀)
    (e₁ : X₁ ≅ F.obj Y₁) (comm : e₀.hom ≫ F.map g = f ≫ e₁.hom) :
    double f hi₀₁ ≅ (F.mapHomologicalComplex c).obj (double g hi₀₁) :=
  doubleIso f hi₀₁ h _ (e₀ ≪≫ F.mapIso (doubleXIso₀ g hi₀₁).symm)
    (e₁ ≪≫ F.mapIso (doubleXIso₁ g hi₀₁ h).symm)
    (by
      show (e₀.hom ≫ F.map (doubleXIso₀ g hi₀₁).inv) ≫ F.map ((double g hi₀₁).d i₀ i₁) =
        f ≫ e₁.hom ≫ F.map (doubleXIso₁ g hi₀₁ h).inv
      rw [double_d g hi₀₁ h, Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc, F.map_comp,
        reassoc_of% comm])
    (fun k h₀ h₁ => F.map_isZero (isZero_double_X g hi₀₁ k h₀ h₁))
    (fun k _ => by
      show F.map ((double g hi₀₁).d i₁ k) = 0
      rw [double_d_eq_zero₀ g hi₀₁ i₁ k h.symm, F.map_zero])

end HomologicalComplex
