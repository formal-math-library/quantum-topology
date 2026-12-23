/-
Exchanging the two factors of a composite of complexes.
-/
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.Additive

/-!
# Exchanging the factors of a composite of complexes

Two pieces of a diagram that are far apart may be met in either order.  On complexes this says
that the composite of `K₁` and `K₂` along one bifunctor is isomorphic to the composite of `K₂`
and `K₁` along another one, as soon as the two bifunctors agree after exchanging their
arguments, naturally in both.  The isomorphism carries the sign rule of total complexes.

## Main results

* `FoamCat.mapBifunctorIsoOfNatIso`: composites along isomorphic bifunctors are isomorphic.
* `FoamCat.mapBifunctorMapComplexIso`: composing the images of two complexes under functors is
  composing them along the restricted bifunctor.
* `FoamCat.mapBifunctorExchangeIso`: the exchange of the two factors.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FoamCat

section NatIso

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [HasZeroMorphisms C₁]
  [HasZeroMorphisms C₂] [Preadditive D]
  {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
  [TotalComplexShape c₁ c₂ c]
  {F G : C₁ ⥤ C₂ ⥤ D} [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
  (α : F ≅ G) (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Isomorphic bifunctors give isomorphic double complexes. -/
def mapBifunctorHomologicalComplexIso :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂ ≅
      ((G.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂ :=
  Hom.isoOfComponents
    (fun i₁ => Hom.isoOfComponents (fun i₂ => (α.app (K₁.X i₁)).app (K₂.X i₂))
      (fun i₂ i₂' _ => by dsimp; exact ((α.hom.app _).naturality _).symm))
    (fun i₁ i₁' _ => by
      ext i₂
      dsimp
      exact (NatTrans.congr_app (α.hom.naturality (K₁.d i₁ i₁')) (K₂.X i₂)).symm)

variable [DecidableEq J] [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor K₁ K₂ G c]

/-- Composites along isomorphic bifunctors are isomorphic. -/
def mapBifunctorIsoOfNatIso : mapBifunctor K₁ K₂ F c ≅ mapBifunctor K₁ K₂ G c :=
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexIso α K₁ K₂) c

end NatIso

section MapComplex

variable {C₁ C₂ A₁ A₂ D : Type*} [Category C₁] [Category C₂] [Category A₁] [Category A₂]
  [Category D] [Preadditive C₁] [Preadditive C₂] [Preadditive A₁] [Preadditive A₂]
  [Preadditive D] {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
  (G₁ : C₁ ⥤ A₁) [G₁.Additive] (G₂ : C₂ ⥤ A₂) [G₂.Additive]
  (F : A₁ ⥤ A₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/-- The bifunctor `(X, Y) ↦ F (G₁ X) (G₂ Y)`. -/
abbrev restrictBifunctor : C₁ ⥤ C₂ ⥤ D :=
  G₁ ⋙ F ⋙ (Functor.whiskeringLeft C₂ A₂ D).obj G₂

instance : (restrictBifunctor G₁ G₂ F).Additive where
  map_add {X Y f g} := by ext Z; simp

instance (X : C₁) : ((restrictBifunctor G₁ G₂ F).obj X).Additive :=
  inferInstanceAs (G₂ ⋙ F.obj (G₁.obj X)).Additive

variable (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The double complex of two images is the double complex of the restricted bifunctor. -/
def mapBifunctorHomologicalComplexMapIso :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).obj ((G₁.mapHomologicalComplex c₁).obj K₁)).obj
        ((G₂.mapHomologicalComplex c₂).obj K₂) ≅
      (((restrictBifunctor G₁ G₂ F).mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂ :=
  Hom.isoOfComponents (fun i₁ => Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun i₂ i₂' _ => by simp)) (fun i₁ i₁' _ => by ext; simp)

variable [DecidableEq J]
  [HasMapBifunctor ((G₁.mapHomologicalComplex c₁).obj K₁) ((G₂.mapHomologicalComplex c₂).obj K₂)
    F c]
  [HasMapBifunctor K₁ K₂ (restrictBifunctor G₁ G₂ F) c]

/-- Composing the images of two complexes under functors is composing them along the
restricted bifunctor. -/
def mapBifunctorMapComplexIso :
    mapBifunctor ((G₁.mapHomologicalComplex c₁).obj K₁) ((G₂.mapHomologicalComplex c₂).obj K₂)
        F c ≅
      mapBifunctor K₁ K₂ (restrictBifunctor G₁ G₂ F) c :=
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexMapIso G₁ G₂ F K₁ K₂) c

end MapComplex

section Exchange

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [HasZeroMorphisms C₁]
  [HasZeroMorphisms C₂] [Preadditive D]
  {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
  [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c] [TotalComplexShapeSymmetry c₁ c₂ c]
  [TotalComplexShapeSymmetry c₂ c₁ c] [DecidableEq J]
  {F : C₁ ⥤ C₂ ⥤ D} [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  {G : C₂ ⥤ C₁ ⥤ D} [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
  (α : F ≅ G.flip) (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
  [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor K₂ K₁ G c]

/-- The composite of `K₁` and `K₂` along `F` is the composite of `K₂` and `K₁` along `G`, when
`F` is `G` with its arguments exchanged. -/
def mapBifunctorExchangeIso : mapBifunctor K₁ K₂ F c ≅ mapBifunctor K₂ K₁ G c :=
  mapBifunctorIsoOfNatIso c α K₁ K₂ ≪≫ mapBifunctorFlipIso K₂ K₁ G c

end Exchange

end FoamCat
