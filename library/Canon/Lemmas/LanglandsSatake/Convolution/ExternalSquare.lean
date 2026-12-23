import Canon.Lemmas.LanglandsSatake.Convolution.CodimensionUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.CompositeBounds
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Weight.ClosedExtension

/-!
# Cohomology along products with a fixed factor from the derived mate

Let `θ` compare the inverse image along `g × 1` of `- ⊠ C` with the product with `C` of that along
`g`. Where its derived mate is invertible at the parts of relative dimension of a module, the
cohomology of the right adjoints on them is carried by `- ⊠ C`; the same holds for `1 × g`. The
parts of a quasi-coherent module are quasi-coherent, so it is enough to have it there.

## Main results

* `LanglandsSatake.nonempty_homology_parts_map_id_iso`,
  `LanglandsSatake.nonempty_homology_parts_id_map_iso`
* `LanglandsSatake.isQuasicoherentDModule_extendFromOpen_of_isClosed`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_prod
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

/-- A transformation invertible at the shift by zero of an object is invertible at it. -/
theorem isIso_app_of_shift_zero {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    {F G : C ⥤ D} (α : F ⟶ G) (X : C) (h : IsIso (α.app (X⟦(0 : ℤ)⟧))) : IsIso (α.app X) :=
  (NatTrans.isIso_app_iff_of_iso α ((shiftFunctorZero C ℤ).app X)).1 h

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- An extension from an open and closed part of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentDModule_extendFromOpen_of_isClosed {X : Over (Spec (CommRingCat.of k))}
    {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule X ((extendFromOpen W (differentialOperatorSheaf X)).obj M) := by
  have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hW)
  exact isQuasicoherentDModule_extendFromOpen_of_quasiCompact W hM

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  (g : X ⟶ Y) [Smooth g.left]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  (N : SheafOfModules.{u} (differentialOperatorSheaf X))
  (C : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- **The cohomology on the parts along `g × 1`** from the derived mate. -/
theorem nonempty_homology_parts_map_id_iso [Smooth (prod.map g (𝟙 Z)).left]
    (θ : (externalProduct Y Z).flip.obj C ⋙
        (transferBimodule (prod.map g (𝟙 Z))).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct X Z).flip.obj C)
    (hmate : ∀ (r m : ℤ), IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map g (𝟙 Z))).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart g r)
          (differentialOperatorSheaf X)).obj N))⟦m⟧)))
    (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map g (𝟙 Z))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct X Z).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))).obj C) := by
  have : IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map g (𝟙 Z))).sheafTensorHomAdjunction θ).app
        ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart g r)
          (differentialOperatorSheaf X)).obj N))) :=
    isIso_app_of_shift_zero _ _ (hmate r 0)
  exact nonempty_homology_kInjectiveDerived_iso_of_isIso_mate
    (transferBimodule g).sheafTensorHomAdjunction
    (transferBimodule (prod.map g (𝟙 Z))).sheafTensorHomAdjunction θ _ j

/-- **The cohomology on the parts along `1 × g`** from the derived mate. -/
theorem nonempty_homology_parts_id_map_iso [Smooth (prod.map (𝟙 Z) g).left]
    (θ : (externalProduct Z Y).obj C ⋙
        (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct Z X).obj C)
    (hmate : ∀ (r m : ℤ), IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart g r)
          (differentialOperatorSheaf X)).obj N))⟦m⟧)))
    (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map (𝟙 Z) g)).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct Z X).obj C).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)))) ≅
      ((externalProduct Z Y).obj C).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))) := by
  have : IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorHomAdjunction θ).app
        ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart g r)
          (differentialOperatorSheaf X)).obj N))) :=
    isIso_app_of_shift_zero _ _ (hmate r 0)
  exact nonempty_homology_kInjectiveDerived_iso_of_isIso_mate
    (transferBimodule g).sheafTensorHomAdjunction
    (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorHomAdjunction θ _ j

end LanglandsSatake

end
