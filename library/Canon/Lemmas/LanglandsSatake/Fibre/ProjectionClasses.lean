/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Fibre.AffineSpaceConstant
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Classes under inverse image along a projection

Inverse image of modules along a smooth map of pure dimension is exact and induces, up to a shift,
the extraordinary inverse image of holonomic complexes. Where that is fully faithful, as along
`A¹ × Y ⟶ Y`, it is bijective on the classes of holonomic modules.

## Main results

* `LanglandsSatake.bijective_mapExactFunctor_of_bijective_map`
* `LanglandsSatake.bijective_comp_mapExactFunctor_modulePullback`
* `LanglandsSatake.bijective_comp_mapExactFunctor_lineProjection`
-/

universe w w₁ w₂ t t' u u' v v'

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

section Abstract

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A] [HasExt.{w₁} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{t'} B] [HasExt.{w₂} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor is bijective on classes of degree `n` when its derived functor is bijective on
the maps they are. -/
theorem bijective_mapExactFunctor_of_bijective_map {X Y : A} {n : ℕ}
    (h : Function.Bijective fun f : (singleFunctor A 0).obj X ⟶
      ((singleFunctor A 0).obj Y)⟦(n : ℤ)⟧ => F.mapDerivedCategory.map f) :
    Function.Bijective fun y : Ext.{w₁} X Y n => y.mapExactFunctor F := by
  let ι := F.mapDerivedCategorySingleFunctor 0
  let c := (F.mapDerivedCategory.commShiftIso (n : ℤ)).app ((singleFunctor A 0).obj Y) ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (ι.app Y)
  refine (Ext.homEquiv.bijective.of_comp_iff' _).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun y => ?_))
    (((ι.app X).homCongr c).bijective.comp
      (h.comp (Ext.homEquiv (X := X) (Y := Y) (n := n)).bijective))
  refine Eq.trans ?_ (Ext.mapExactFunctor_hom F y).symm
  simp [c, ι, Iso.homCongr, ShiftedHom.map]

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {Z Y : SmoothVariety k} (p : Z ⟶ Y)
  [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))]
  [PreservesFiniteLimits (modulePullback p.hom)]
  [PreservesFiniteColimits (modulePullback p.hom)]
  {O₀ N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {O : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
  (hO : haveI := Y.property.1; IsHolonomicDModule O₀)
  (hN : haveI := Y.property.1; IsHolonomicDModule N)
  (u : O ⟶ (modulePullback p.hom).obj O₀) [IsIso u] (m : ℕ)

omit [IsAlgClosed k] in
include P hO hN in
/-- **Inverse image along a smooth map is bijective on classes of holonomic modules** when the
extraordinary inverse image is fully faithful. -/
theorem bijective_comp_mapExactFunctor_modulePullback (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom p)] (hff : (P.holPull p).FullyFaithful) :
    Function.Bijective fun y : Ext.{w₁} O₀ N m =>
      (Ext.mk₀ u).comp (y.mapExactFunctor (modulePullback p.hom)) (zero_add m) := by
  have := Y.property.1
  have := Z.property.1
  have := Z.property.2.2
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d _
  let Q := holonomicComplexes.{w} Y.obj
  let M := ObjectProperty.lift _ Q.ι fun K => K.property.1.2
  let e : P.holPull p ⋙ (holonomicComplexes.{w} Z.obj).ι ≅
      Q.ι ⋙ (modulePullback p.hom).mapDerivedCategory ⋙ shiftFunctor _ (d : ℤ) :=
    ObjectProperty.liftCompιIso _ _ _ ≪≫
      Functor.isoWhiskerLeft Q.ι (shriekPullbackSmoothIso p.hom d) ≪≫
      Functor.isoWhiskerLeft M (Functor.isoWhiskerRight
        ((isStalkFlat_transferBimodule p.hom).derivedTensorIsoOfFlat (constantsHom Y.obj))
          (shiftFunctor _ (d : ℤ)))
  let K₀ : Q.FullSubcategory := ⟨_, holonomicComplexes_single _ hO⟩
  let K₁ : Q.FullSubcategory := ⟨((singleFunctor _ 0).obj N)⟦(m : ℤ)⟧,
    ObjectProperty.IsStableUnderShiftBy.le_shift _ (holonomicComplexes_single _ hN)⟩
  have hF : Function.Bijective fun f : K₀.obj ⟶ K₁.obj =>
      (modulePullback p.hom).mapDerivedCategory.map f := by
    let E := ((hff.comp (holonomicComplexes.{w} Z.obj).fullyFaithfulι).ofIso e).homEquiv
      (X := K₀) (Y := K₁)
    refine (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor
      (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj)))
        (d : ℤ))).homEquiv).bijective.of_comp_iff' _).1 ?_
    exact E.bijective.comp (Q.fullyFaithfulι.homEquiv (X := K₀) (Y := K₁)).symm.bijective
  let g : Ext.{w₂} ((modulePullback p.hom).obj O₀) ((modulePullback p.hom).obj N) m ≃
      Ext.{w₂} O ((modulePullback p.hom).obj N) m :=
    { toFun := fun x => (Ext.mk₀ u).comp x (zero_add m)
      invFun := fun x => (Ext.mk₀ (inv u)).comp x (zero_add m)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  exact g.bijective.comp
    (bijective_mapExactFunctor_of_bijective_map (modulePullback p.hom) hF)

include P hO hN in
/-- **Inverse image along the projection from the product with a line is bijective on classes of
holonomic modules.** -/
theorem bijective_comp_mapExactFunctor_lineProjection
    (f : Z ≅ pullbackVariety (toPoint affineLineVariety) (toPoint Y))
    (hf : f.hom ≫ pullbackSnd (toPoint affineLineVariety) (toPoint Y) = p) :
    Function.Bijective fun y : Ext.{w₁} O₀ N m =>
      (Ext.mk₀ u).comp (y.mapExactFunctor (modulePullback p.hom)) (zero_add m) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨hff⟩ := nonempty_fullyFaithful_pull_comp I.operations f.hom
    (pullbackSnd (toPoint affineLineVariety) (toPoint Y))
    (nonempty_fullyFaithful_pull_of_iso I.operations f)
    (nonempty_fullyFaithful_holPull_affineLineProduct P Y)
  subst hf
  have h₁ := smoothOfRelativeDimension_pullbackSnd (affineLineVariety (k := k)) Y 1
  have : SmoothOfRelativeDimension 1 (toSchemeHom (f.hom ≫
      pullbackSnd (toPoint affineLineVariety) (toPoint Y))) :=
    haveI : IsIso (toSchemeHom f.hom) := inferInstanceAs (IsIso ((Over.forget _).map f.hom.hom))
    smoothOfRelativeDimension_comp (n := 0) (m := 1) (hg := h₁) _ _
  exact bijective_comp_mapExactFunctor_modulePullback P _ hO hN u m 1 hff

end LanglandsSatake

end
