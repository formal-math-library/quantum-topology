/-
Functors with dense inclusions lift to linear Gray categories with a central functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Factor

/-!
# Completions of linear Gray categories over a braided category

An endofunctor of linear Gray categories with a natural inclusion whose values generate, such as a
completion, lifts to linear Gray categories with a central functor from a braided category `E`.

* `FurtherProofs.MultifusionClassification.centralLift`: the lift.
* `FurtherProofs.MultifusionClassification.centralLiftInclusion`: the inclusion.
* `FurtherProofs.MultifusionClassification.centralLift_map_twist`: the lift carries twists to
  twists.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {i j l : ι}
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The morphism to the target of a dense functor with the image of the central functor. -/
noncomputable def toPushed (X : CentralCat.{w, u} k ι E) {D : LinearGrayCat.{w, u} k ι}
    {Φ : X.toGrayCat ⟶ D} (hΦ : IsAdditivelyDense Φ) :
    X ⟶ CentralCat.mk D (extendedCentral X.central hΦ) :=
  CentralCat.Hom.mk Φ
    { iso := fun i => Iso.refl (X.central.fn i ⋙ Φ.endMap i)
      isMonoidal := fun i => inferInstanceAs (NatTrans.IsMonoidal (𝟙 (X.central.fn i ⋙ Φ.endMap i)))
      halfBraiding := fun e {i j} x => by
        refine (compat_iff (Φ := Φ) (J := X.central) (J' := extendedCentral X.central hΦ)
          (t := fun i => Iso.refl (X.central.fn i ⋙ Φ.endMap i)) (e := e) (x := x)).2 ?_
        change _ ≫ (D.actLeft (Φ.obj i j x)).map (𝟙 _) = (D.actRight (Φ.obj i j x)).map (𝟙 _) ≫
          (CentralEnd.pushBraiding (hΦ.hasImage (X.central.obj e)) (Φ.obj i j x)).hom
        rw [CentralEnd.pushBraiding_obj, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }

section Lift

variable {F : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι} (η : 𝟭 _ ⟶ F)
  (hη : ∀ D, IsAdditivelyDense (η.app D))

/-- The morphism over `E` that a functor with a dense inclusion assigns to a morphism over `E`. -/
noncomputable def liftMap {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) :
    CentralCat.mk (F.obj X.toGrayCat) (extendedCentral X.central (hη _)) ⟶
      CentralCat.mk (F.obj Y.toGrayCat) (extendedCentral Y.central (hη _)) :=
  factor (toPushed X (hη X.toGrayCat)) (F.map Φ.functor)
    (η.naturality Φ.functor ▸ (Φ ≫ toPushed Y (hη Y.toGrayCat)).compat) (hη X.toGrayCat)

/-- The morphisms are natural for the dense inclusions. -/
theorem toPushed_liftMap {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) :
    toPushed X (hη X.toGrayCat) ≫ liftMap η hη Φ = Φ ≫ toPushed Y (hη Y.toGrayCat) := by
  have h {Z : CentralCat.{w, u} k ι E} (f : X ⟶ Z) {G : X.toGrayCat ⟶ Z.toGrayCat}
      (h : f.functor = G) : CentralCat.Hom.mk G (h ▸ f.compat) = f := by
    subst h
    rfl
  exact (comp_factor _ _ _ _).trans (h _ _)

/-- The lift of a functor with a dense inclusion to linear Gray categories over `E`. -/
noncomputable def centralLift : CentralCat.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E where
  obj X := CentralCat.mk (F.obj X.toGrayCat) (extendedCentral X.central (hη _))
  map := liftMap η hη
  map_id X := hom_ext_of_comp (η := toPushed X (hη _)) (F.map_id _)
    ((toPushed_liftMap η hη (𝟙 X)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {X Y Z} Φ Ψ := hom_ext_of_comp (η := toPushed X (hη _)) (F.map_comp _ _) (by
    rw [toPushed_liftMap, ← Category.assoc, toPushed_liftMap, Category.assoc, Category.assoc,
      toPushed_liftMap])

/-- The inclusion in the lift. -/
noncomputable def centralLiftInclusion : 𝟭 (CentralCat.{w, u} k ι E) ⟶ centralLift η hη where
  app X := toPushed X (hη _)
  naturality _ _ Φ := (toPushed_liftMap η hη Φ).symm

/-- The lift carries twists to twists. -/
theorem centralLift_map_twist (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) :
    (centralLift η hη).map ((CentralCat.twist θ).app X) =
      (CentralCat.twist θ).app ((centralLift η hη).obj X) :=
  hom_ext_of_comp (η := toPushed X (hη _)) (F.map_id _)
    ((toPushed_liftMap η hη _).trans ((CentralCat.twist θ).naturality _).symm)

end Lift

end FurtherProofs.MultifusionClassification
