import Canon.CobordismLurie.FunctorCategory.Proofs.Transfer
import Canon.CobordismProgram.Powers.Proofs.HomSpacesExp
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.Other.Proofs.HigherCategory.SegalSpace.FunctorCategory

/-!
# Symmetric monoidal functors as maps of diagrams and as coherent transformations

For two diagrams `P` and `C` over Segal's category `Canon.GammaSpace.functorCategory P C` is the
core of the spaces of maps from the products of `P` with the represented multi-simplicial sets to
`C`. The symmetric monoidal functors `HigherCat.SymmMonoidalFunctor` are the objects of the space
`HigherCat.symmMonoidalFun` of homotopy coherent transformations out of the products with the
walking cells. When `C` is injectively fibrant and a symmetric monoidal complete n-fold Segal
space, the maps out of the walking cells are weakly equivalent to both.

## Main definitions and results

* `Published3.Links.SymmMonoidalFunctor.isWeakEquivalence_toFunctorCategory`
* `Published3.Links.SymmMonoidalFunctor.isWeakEquivalence_toSymmMonoidalFun`
* `Published3.Links.SymmMonoidalFunctor.objectsEquiv`: the symmetric monoidal functors agree up to
  equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon Canon.GammaSpace CobordismLow.Powers CobordismProgram.Powers HigherCat.Bridge
open CobordismLurie.FunctorCategory

namespace Published3.Links.SymmMonoidalFunctor

variable {n : ℕ} (P C : GammaSpace.{0} n)

/-- A diagram is the pointed form of its functor. -/
noncomputable def pointedFormOfGammaSpace : pointedForm (ofGammaSpace P) ≅ P :=
  Functor.isoWhiskerLeft (indexEquivalence n).inverse (uncurryOfGammaSpaceIso P) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (indexEquivalence n).counitIso P ≪≫ Functor.leftUnitor P

/-- The maps out of the walking cells into the spaces of maps from `P` to `C`. -/
noncomputable abbrev cellFunctors : MultiSimplicialSpace.{0} n := cellMaps (homSpaces P C)

/-- Evaluation at the generic cells. -/
noncomputable def toFunctorCategory : cellFunctors P C ⟶ functorCategory P C :=
  cellMapsToCore (homSpaces P C)

/-- A map out of a walking cell as a homotopy coherent transformation. -/
noncomputable def toSymmMonoidalFun :
    cellFunctors P C ⟶ HigherCat.symmMonoidalFun (ofGammaSpace P) (ofGammaSpace C) :=
  cellMapsMap (homSpacesMap (pointedFormOfGammaSpace P).hom C) ≫
    cellsToModel (ofGammaSpace P) C ≫
      { app _ := HigherCat.coherentNat.postcomp _ (uncurryOfGammaSpaceIso C).inv
        naturality _ _ _ :=
          HigherCat.coherentNat.precomp_postcomp _ (uncurryOfGammaSpaceIso C).inv }

variable {C} (hC : C.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C)

include hC hC'

/-- The maps out of the walking cells are weakly equivalent to the core of the spaces of maps. -/
theorem isWeakEquivalence_toFunctorCategory (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((toFunctorCategory P C).app k) :=
  isWeakEquivalence_cellMapsToCore (isCompleteSegalSpace_direction_homSpaces hC hC' P)
    (isInjectivelyFibrant_homSpaces P hC') k

omit hC

/-- The maps out of the walking cells are weakly equivalent to the homotopy coherent
transformations. -/
theorem isWeakEquivalence_toSymmMonoidalFun (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((toSymmMonoidalFun P C).app k) := by
  let e := pointedFormOfGammaSpace P
  have h₁ : ∀ κ, IsIso ((homSpacesMap e.hom C).app κ) := fun κ =>
    Iso.isIso_hom (mapSpace.isoOfIso (whiskerRightIso e (shape κ.unop)).symm C)
  have h₂ : IsIso (homSpacesMap e.hom C) := NatIso.isIso_of_isIso_app _
  have h₃ : IsIso (mapSpace.postcomp (cellShape k.unop) (homSpacesMap e.hom C)) :=
    ⟨mapSpace.postcomp _ (inv (homSpacesMap e.hom C)),
      by rw [← mapSpace.postcomp_comp, IsIso.hom_inv_id, mapSpace.postcomp_id],
      by rw [← mapSpace.postcomp_comp, IsIso.inv_hom_id, mapSpace.postcomp_id]⟩
  have h₄ := isIso_coherentNat_postcomp (prodDiagram (ofGammaSpace P) (cellShape k.unop))
    (uncurryOfGammaSpaceIso C).symm
  exact (@IsWeakEquivalence.of_isIso _ _ _ h₃).comp
    ((isWeakEquivalence_toModel (ofGammaSpace P) C hC' _).comp
      (@IsWeakEquivalence.of_isIso _ _ _ h₄))

include hC

/-- The symmetric monoidal functors from `P` to `C` in the two senses agree up to equivalence. -/
noncomputable def objectsEquiv :
    SSet.π₀ ((functorCategory P C).obj (op (HigherCat.zeroIndex n))) ≃
      SSet.π₀ (HigherCat.symmMonoidalFun (ofGammaSpace P) (ofGammaSpace C)).core :=
  (Equiv.ofBijective _ (isWeakEquivalence_toFunctorCategory P hC hC' _).bijective_mapπ₀).symm.trans
    (Equiv.ofBijective _ (isWeakEquivalence_toSymmMonoidalFun P hC' _).bijective_mapπ₀)

/-- Every homotopy coherent symmetric monoidal functor is equivalent to one given by a map of
diagrams. -/
theorem exists_objectsEquiv_eq
    (F : HigherCat.SymmMonoidalFunctor (ofGammaSpace P) (ofGammaSpace C)) :
    ∃ G : (functorCategory P C).obj (op (HigherCat.zeroIndex n)) _⦋0⦌,
      objectsEquiv P hC hC' (SSet.π₀.mk G) = SSet.π₀.mk F := by
  obtain ⟨G, hG⟩ := ((objectsEquiv P hC hC').symm (SSet.π₀.mk F)).mk_surjective
  exact ⟨G, (congrArg _ hG).trans (Equiv.apply_symm_apply _ _)⟩

end Published3.Links.SymmMonoidalFunctor
