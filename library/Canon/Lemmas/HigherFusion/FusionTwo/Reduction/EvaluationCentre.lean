/-
Evaluating an endotransformation of the identity gives an object of a Drinfeld centre.
-/
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Evaluation of endotransformations of the identity

The component at an object `J` of a strong transformation of the identity pseudofunctor to
itself has a half-braiding with every endomorphism `g` of `J`, the inverse of the naturality
square at `g`.  This is a monoidal functor from the endotransformations, with composition, to
the Drinfeld centre of the endomorphisms of `J`.

* `HigherFusion.Reduction.evalCentre`: the functor.
* `HigherFusion.Reduction.halfBraiding_evalCentre`: its half-braidings are the inverse squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] (J : D)

/-- The inverse of a composite of two squares, with the associators. -/
theorem inv_pasted {X : D} {t g g' : X ⟶ X} (e : g ≫ t ≅ t ≫ g) (e' : g' ≫ t ≅ t ≫ g')
    (E : (g ≫ g') ≫ t ≅ t ≫ g ≫ g')
    (h : E.hom = (α_ g g' t).hom ≫ g ◁ e'.hom ≫ (α_ g t g').inv ≫ e.hom ▷ g' ≫
      (α_ t g g').hom) :
    E.inv = (α_ t g g').inv ≫ e.inv ▷ g' ≫ (α_ g t g').hom ≫ g ◁ e'.inv ≫
      (α_ g g' t).inv := by
  rw [← cancel_epi E.hom, Iso.hom_inv_id, h]
  simp

/-- The inverse square of a natural square is natural. -/
theorem inv_square {X : D} {t t' g g' : X ⟶ X} {a : t ⟶ t'} {η : g ⟶ g'}
    (e : g ≫ t ≅ t ≫ g) (e' : g' ≫ t' ≅ t' ≫ g')
    (h : g ◁ a ≫ η ▷ t' ≫ e'.hom = e.hom ≫ a ▷ g ≫ t' ◁ η) :
    a ▷ g ≫ t' ◁ η ≫ e'.inv = e.inv ≫ g ◁ a ≫ η ▷ t' := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h, Iso.hom_inv_id,
    Category.comp_id]

/-- The half-braiding of the component at `J` of an endotransformation of the identity. -/
def componentHalfBraiding (θ : EndMonoidal (Pseudofunctor.id D)) :
    HalfBraiding (C := EndMonoidal J) (θ.app J) where
  β g := (θ.naturality g).symm
  monoidal g g' := by
    refine inv_pasted (D := D) (θ.naturality g) (θ.naturality g') (θ.naturality (g ≫ g')) ?_
    have h := θ.naturality_comp g g'
    simp only [Pseudofunctor.id_mapComp, Iso.refl_hom] at h
    erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id] at h
    exact h
  naturality {g g'} η := by
    have h := inv_square (D := D) (a := 𝟙 (θ.app J)) (η := η) (θ.naturality g) (θ.naturality g')
      (by
        erw [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp,
          Category.id_comp]
        exact θ.naturality_naturality η)
    erw [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp,
      Category.id_comp] at h
    exact h

/-- Components of modifications commute with the half-braidings. -/
theorem modification_comm {θ φ : EndMonoidal (Pseudofunctor.id D)} (Γ : θ ⟶ φ)
    (g : EndMonoidal J) :
    Γ.as.app J ▷ g ≫ (φ.naturality g).inv = (θ.naturality g).inv ≫ g ◁ Γ.as.app J := by
  have h := inv_square (D := D) (a := Γ.as.app J) (η := 𝟙 g) (θ.naturality g) (φ.naturality g)
    (by
      erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
      exact Γ.as.naturality g)
  erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- The left unitor, after identities. -/
theorem leftUnitor_eq_comp (t : J ⟶ J) :
    (λ_ t).hom = 𝟙 (𝟙 J) ▷ t ≫ 𝟙 (𝟙 J ≫ t) ≫ (λ_ t).hom := by
  simp

/-- The right unitor, after identities. -/
theorem rightUnitor_eq_comp (t : J ⟶ J) :
    (ρ_ t).hom = t ◁ 𝟙 (𝟙 J) ≫ 𝟙 (t ≫ 𝟙 J) ≫ (ρ_ t).hom := by
  simp

/-- The inverse of a pasted square. -/
theorem vcomp_square (s t g : J ⟶ J) (e : g ≫ s ≅ s ≫ g) (e' : g ≫ t ≅ t ≫ g)
    (E : g ≫ s ≫ t ≅ (s ≫ t) ≫ g)
    (h : E.hom = (α_ g s t).inv ≫ e.hom ▷ t ≫ (α_ s g t).hom ≫ s ◁ e'.hom ≫
      (α_ s t g).inv) :
    𝟙 (s ≫ t) ▷ g ≫ E.inv = ((α_ s t g).hom ≫ s ◁ e'.inv ≫ (α_ s g t).inv ≫
      e.inv ▷ t ≫ (α_ g s t).hom) ≫ g ◁ 𝟙 (s ≫ t) := by
  rw [Bicategory.id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id,
    ← cancel_epi E.hom, Iso.hom_inv_id, h]
  simp

/-- The component at `J` of the endotransformations of the identity. -/
def evalEnd : EndMonoidal (Pseudofunctor.id D) ⥤ EndMonoidal J where
  obj θ := θ.app J
  map Γ := Γ.as.app J

/-- Components turn composition into composition. -/
instance evalEndMonoidal : (evalEnd J).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun θ φ ψ => by
        change 𝟙 (θ.app J ≫ φ.app J) ▷ ψ.app J ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ θ.app J ◁ 𝟙 (φ.app J ≫ ψ.app J) ≫ 𝟙 _
        simp
      left_unitality := fun θ => (leftUnitor_eq_comp J (θ.app J))
      right_unitality := fun θ => (rightUnitor_eq_comp J (θ.app J)) }

/-- **Evaluation at an object, into the Drinfeld centre of its endomorphisms.** -/
def evalCentre : EndMonoidal (Pseudofunctor.id D) ⥤ TensorCat.DrinfeldCenter (EndMonoidal J) :=
  Center.liftFunctor (evalEnd J) (componentHalfBraiding J) (modification_comm J)

/-- The unit squares of the composite. -/
theorem evalEnd_unit (g : EndMonoidal J) :
    MonoidalCategoryStruct.whiskerRight (Functor.LaxMonoidal.ε (evalEnd J)) g ≫
        ((componentHalfBraiding J
          (MonoidalCategoryStruct.tensorUnit (EndMonoidal (Pseudofunctor.id D)))).β g).hom =
      ((MonoidalCategoryStruct.tensorUnit (Center (EndMonoidal J))).2.β g).hom ≫
        MonoidalCategoryStruct.whiskerLeft g (Functor.LaxMonoidal.ε (evalEnd J)) := by
  change 𝟙 (𝟙 J) ▷ g ≫ ((λ_ g).hom ≫ (ρ_ g).inv) = ((λ_ g).hom ≫ (ρ_ g).inv) ≫ g ◁ 𝟙 (𝟙 J)
  simp

/-- The squares of a composite are the pasted squares. -/
theorem evalEnd_tensor (θ φ : EndMonoidal (Pseudofunctor.id D)) (g : EndMonoidal J) :
    MonoidalCategoryStruct.whiskerRight (Functor.LaxMonoidal.μ (evalEnd J) θ φ) g ≫
        ((componentHalfBraiding J (MonoidalCategoryStruct.tensorObj θ φ)).β g).hom =
      ((α_ (θ.app J) (φ.app J) g).hom ≫ θ.app J ◁ ((componentHalfBraiding J φ).β g).hom ≫
        (α_ (θ.app J) g (φ.app J)).inv ≫ ((componentHalfBraiding J θ).β g).hom ▷ φ.app J ≫
          (α_ g (θ.app J) (φ.app J)).hom) ≫
        MonoidalCategoryStruct.whiskerLeft g (Functor.LaxMonoidal.μ (evalEnd J) θ φ) := by
  change 𝟙 (θ.app J ≫ φ.app J) ▷ g ≫ ((θ ≫ φ).naturality g).inv = _ ≫ g ◁ 𝟙 (θ.app J ≫ φ.app J)
  exact vcomp_square J (θ.app J) (φ.app J) g (θ.naturality g) (φ.naturality g)
    ((θ ≫ φ).naturality g) (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom θ φ g)

/-- The evaluation is monoidal. -/
instance evalCentreMonoidal : (evalCentre J).Monoidal :=
  Center.liftFunctorMonoidal (evalEnd J) (componentHalfBraiding J) (modification_comm J)
    (evalEnd_unit J) (evalEnd_tensor J)

/-- The half-braiding of a value of the evaluation is the inverse naturality square. -/
theorem halfBraiding_evalCentre (θ : EndMonoidal (Pseudofunctor.id D)) (g : EndMonoidal J) :
    TensorCat.DrinfeldCenter.halfBraiding ((evalCentre J).obj θ) g = (θ.naturality g).symm :=
  rfl

end HigherFusion.Reduction

end
