import Canon.Lemmas.InfinityCat.Operators.PointwiseUnit

/-!
# Families of objects in the pointwise structure

Families over `K` of objects and arrows of the infinity-category underlying a symmetric monoidal one
are those of the pointwise structure over the pointed set with one point.

## Main definitions and results

* `InfinityCat.Operators.underlyingFamilies C K`
* `InfinityCat.Operators.exists_comp_underlyingFamilies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.Operators

variable (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u})

/-- Families of objects, as objects of the pointwise structure. -/
def underlyingFamilies : (ihom K).obj (underlying C.proj : SSet.{u}) ⟶ (pointwise C K).total :=
  (isPullback_pointwise C K).lift ((ihom K).map (underlying C.proj).ι) (SSet.const (NFin.pt 1))
    ((ihom_map_fibre_ι_comp K C.proj (NFin.pt 1)).trans (SSet.const_comp _ _).symm)

/-- They are families of objects. -/
@[reassoc]
theorem underlyingFamilies_comp_pointwiseFun :
    underlyingFamilies C K ≫ pointwiseFun C K = (ihom K).map (underlying C.proj).ι :=
  (isPullback_pointwise C K).lift_fst _ _ _

/-- They lie over the pointed set with one point. -/
@[reassoc]
theorem underlyingFamilies_comp_proj :
    underlyingFamilies C K ≫ (pointwise C K).proj = SSet.const (NFin.pt 1) :=
  (isPullback_pointwise C K).lift_snd _ _ _

instance : Mono (underlyingFamilies C K) := by
  have : Mono ((ihom K).map (underlying C.proj).ι) := inferInstance
  rw [← underlyingFamilies_comp_pointwiseFun] at this
  exact mono_of_mono _ (pointwiseFun C K)

/-- Evaluation, in two steps. -/
@[reassoc]
theorem pointwiseFun_comp_evalAt (k : K _⦋0⦌) :
    pointwiseFun C K ≫ SSet.evalAt C.total k = pointwiseEvalMap C K k := by
  rw [SSet.evalAt, pointwiseEvalMap, comp_lift_assoc, comp_const, Category.comp_id]

/-- The values of a family. -/
@[reassoc]
theorem underlyingFamilies_comp_evalMap (k : K _⦋0⦌) :
    underlyingFamilies C K ≫ pointwiseEvalMap C K k =
      SSet.evalAt _ k ≫ (underlying C.proj).ι := by
  have h : SSet.evalAt (underlying C.proj : SSet.{u}) k ≫ (underlying C.proj).ι =
      (ihom K).map (underlying C.proj).ι ≫ SSet.evalAt C.total k := by
    simp only [SSet.evalAt, Category.assoc, ← ihom.ev_naturality]
    rfl
  rw [h, ← underlyingFamilies_comp_pointwiseFun, Category.assoc, pointwiseFun_comp_evalAt]

/-- What lies over the pointed set with one point is a family of objects. -/
theorem exists_comp_underlyingFamilies {T : SSet.{u}} (g : T ⟶ (pointwise C K).total)
    (hg : g ≫ (pointwise C K).proj = SSet.const (NFin.pt 1)) :
    ∃ h : T ⟶ (ihom K).obj (underlying C.proj : SSet.{u}), h ≫ underlyingFamilies C K = g := by
  have e : (g ≫ pointwiseFun C K) ≫ (ihom K).map C.proj = SSet.const
    (constVertex K (NFin.pt 1)) := by
    rw [Category.assoc, pointwiseFun_comp, reassoc_of% hg]
    exact SSet.const_comp _ _
  have i : (fibreIhomIso K C.proj (NFin.pt 1)).hom ≫ (ihom K).map (fibre C.proj (NFin.pt 1)).ι =
      (fibre ((ihom K).map C.proj) (constVertex K (NFin.pt 1))).ι := by
    rw [← fibreIhomIso_inv_ι, Iso.hom_inv_id_assoc]
  let h := Subcomplex.lift _ (range_le_fibre _ _ _ e) ≫ (fibreIhomIso K C.proj (NFin.pt 1)).hom
  have e₁ : (h ≫ underlyingFamilies C K) ≫ pointwiseFun C K = g ≫ pointwiseFun C K := by
    rw [Category.assoc, underlyingFamilies_comp_pointwiseFun, Category.assoc]
    exact (congrArg (_ ≫ ·) i).trans (Subcomplex.lift_ι _ _)
  have e₂ : (h ≫ underlyingFamilies C K) ≫ (pointwise C K).proj = g ≫ (pointwise C K).proj := by
    rw [Category.assoc, underlyingFamilies_comp_proj, comp_const, hg]
  exact ⟨h, (isPullback_pointwise C K).hom_ext e₁ e₂⟩

end InfinityCat.Operators

end
