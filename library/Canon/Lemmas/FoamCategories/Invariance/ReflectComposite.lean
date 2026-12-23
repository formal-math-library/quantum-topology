/-
A symmetry reversing the 2-morphisms on composites of completed shifted 1-morphisms.
-/
import Canon.Lemmas.Bicategory.GradedReflection
import Canon.Lemmas.FoamCategories.Invariance.ShiftComposite

/-!
# Symmetries reversing the 2-morphisms and horizontal composites

The functor of such a symmetry on completed shifted 1-morphisms carries a composite to the
composite of the images, naturally in both factors.

## Main results

* `FoamCat.completedReflectIso`, `FoamCat.completedReflectIso_natural`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory Idempotents Opposite

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  (S : Grading.Symmetry B) {a b c : Shifted B}

/-- The idempotent of a composite of images as a map from the image of the composite. -/
def reflectMat (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    ((S.completed a c).obj (op (karComp P Q))).X ⟶
      matComp ((S.completed a b).obj (op P)).X ((S.completed b c).obj (op Q)).X :=
  fun p q => ⟨(matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p p q).1,
    Grading.mem_of_eq (congrArg (· - _) (neg_add _ _)).symm
      (matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p p q).2⟩

/-- The idempotent of a composite of images as a map to the image of the composite. -/
def reflectMatInv (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    matComp ((S.completed a b).obj (op P)).X ((S.completed b c).obj (op Q)).X ⟶
      ((S.completed a c).obj (op (karComp P Q))).X :=
  fun p q => ⟨(matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p p q).1,
    Grading.mem_of_eq (congrArg (_ - ·) (neg_add _ _)).symm
      (matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p p q).2⟩

/-- The entries of the image of a composite of morphisms. -/
theorem completed_karCompMap_val {P P' : Karoubi (Mat_ (a ⟶ b))} {Q Q' : Karoubi (Mat_ (b ⟶ c))}
    (η : P ⟶ P') (θ : Q ⟶ Q') (p : P'.X.ι × Q'.X.ι) (q : P.X.ι × Q.X.ι) :
    (((S.completed a c).map (karCompMap η θ).op).f p q).1 =
      (matCompMap ((S.completed a b).map η.op).f ((S.completed b c).map θ.op).f p q).1 :=
  S.dual_hcomp _ _

/-- The image of a composite is the composite of the images. -/
def completedReflectIso (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    (S.completed a c).obj (op (karComp P Q)) ≅
      karComp ((S.completed a b).obj (op P)) ((S.completed b c).obj (op Q)) where
  hom := ⟨reflectMat S P Q, shiftedMat_hom_ext fun p q => by
    let e := matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p
    have he : e ≫ e ≫ e = e := by
      simp only [e, ← matCompMap_comp, Karoubi.idem]
    refine (shiftedMat_comp₃_val _ _ _ p q).trans (Eq.trans ?_
      ((shiftedMat_comp₃_val e e e p q).symm.trans (congrArg (fun f => (f p q).1) he)))
    exact Finset.sum_congr rfl fun r _ => congrArg (· ≫ _) (S.dual_hcomp _ _)⟩
  inv := ⟨reflectMatInv S P Q, shiftedMat_hom_ext fun p q => by
    let e := matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p
    have he : e ≫ e ≫ e = e := by
      simp only [e, ← matCompMap_comp, Karoubi.idem]
    refine (shiftedMat_comp₃_val _ _ _ p q).trans (Eq.trans ?_
      ((shiftedMat_comp₃_val e e e p q).symm.trans (congrArg (fun f => (f p q).1) he)))
    exact Finset.sum_congr rfl fun r _ => congrArg (_ ≫ ·) (Finset.sum_congr rfl fun r' _ =>
      congrArg (_ ≫ ·) (S.dual_hcomp _ _))⟩
  hom_inv_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    let e := matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p
    have he : e ≫ e = e := by
      simp only [e, ← matCompMap_comp, Karoubi.idem]
    exact (shiftedMat_comp_val _ _ p q).trans ((shiftedMat_comp_val e e p q).symm.trans
      ((congrArg (fun f => (f p q).1) he).trans (S.dual_hcomp _ _).symm))
  inv_hom_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    let e := matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p
    have he : e ≫ e = e := by
      simp only [e, ← matCompMap_comp, Karoubi.idem]
    exact (shiftedMat_comp_val _ _ p q).trans ((shiftedMat_comp_val e e p q).symm.trans
      (congrArg (fun f => (f p q).1) he))

/-- The comparison is natural in both factors. -/
theorem completedReflectIso_natural {P P' : Karoubi (Mat_ (a ⟶ b))}
    {Q Q' : Karoubi (Mat_ (b ⟶ c))} (η : P ⟶ P') (θ : Q ⟶ Q') :
    (S.completed a c).map (karCompMap η θ).op ≫ (completedReflectIso S P Q).hom =
      (completedReflectIso S P' Q').hom ≫
        karCompMap ((S.completed a b).map η.op) ((S.completed b c).map θ.op) :=
  Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    let η' := (S.completed a b).map η.op
    let θ' := (S.completed b c).map θ.op
    have h := matCompMap_idem_comp η' θ'
    have e₃ := shiftedMat_comp_val (matCompMap η'.f θ'.f)
      (matCompMap ((S.completed a b).obj (op P)).p ((S.completed b c).obj (op Q)).p) p q
    have e₄ := shiftedMat_comp_val
      (matCompMap ((S.completed a b).obj (op P')).p ((S.completed b c).obj (op Q')).p)
      (matCompMap η'.f θ'.f) p q
    refine (shiftedMat_comp_val _ _ p q).trans (Eq.trans ?_ (shiftedMat_comp_val _ _ p q).symm)
    refine Eq.trans (Finset.sum_congr rfl fun r _ =>
      congrArg (· ≫ _) (completed_karCompMap_val S η θ p r)) ?_
    exact e₃.symm.trans ((congrArg (fun f => (f p q).1) (h.2.trans h.1.symm)).trans e₄)

end FoamCat

end
