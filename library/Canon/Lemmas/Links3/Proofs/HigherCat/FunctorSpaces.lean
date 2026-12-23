import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.HigherCat.FunctorRestriction
import Canon.Other.Proofs.HigherCategory.SegalSpace.FunctorCategory

/-!
# The spaces of maps out of products with representables

For two diagrams `P` and `C` over Segal's category, `Canon.GammaSpace.homSpaces P C` consists of the
spaces of maps from the products of `P` with the represented multi-simplicial sets to `C`. The
official `HigherCat.symmMonoidalNUpleFun` consists of the homotopy coherent transformations between
the same diagrams. When `C` is injectively fibrant, the two are weakly equivalent.

## Main definition and result

* `Published3.Links.FunctorSpaces.toCoherent`: a map is a coherent transformation.
* `Published3.Links.FunctorSpaces.isWeakEquivalence_toCoherent`
-/

open CategoryTheory MonoidalCategory Opposite
open Canon Canon.GammaSpace CobordismLow.Powers HigherCat.Bridge

namespace Published3.Links.FunctorSpaces

variable {n : ℕ} (P C : GammaSpace.{0} n)

/-- The represented multi-simplicial sets of the two sides have the same elements. -/
def shapeIso (k : MultiSimplex n) :
    CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (HigherCat.representableFunctor.{0} n).obj k ≅
      (indexEquivalence n).functor ⋙ shape k :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.ulift.toIso))

/-- The product of `P` with a represented multi-simplicial set is the same on the two sides. -/
noncomputable def productIso (k : MultiSimplex n) :
    Functor.uncurry.obj (ofGammaSpace P) ⊗
        (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (HigherCat.representableFunctor.{0} n).obj k) ≅
      ofIndex (P ⊗ shape k) :=
  uncurryOfGammaSpaceIso P ⊗ᵢ shapeIso k

/-- The products are natural in the represented multi-simplicial set. -/
theorem productIso_naturality {k k' : MultiSimplex n} (g : k ⟶ k') :
    Functor.uncurry.obj (ofGammaSpace P) ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((HigherCat.representableFunctor.{0} n).map g) ≫ (productIso P k').hom =
      (productIso P k).hom ≫ Functor.whiskerLeft (indexEquivalence n).functor (P ◁ shapeMap g) :=
  rfl

/-- A map out of a product with a represented multi-simplicial set as a homotopy coherent
transformation. -/
noncomputable def coherentMap (k : MultiSimplex n) :
    mapSpace (P ⊗ shape k) C ⟶ HigherCat.coherentNat (Functor.uncurry.obj (ofGammaSpace P) ⊗
      (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (HigherCat.representableFunctor.{0} n).obj k)) (Functor.uncurry.obj (ofGammaSpace C)) :=
  reindexMap (indexEquivalence n).functor (P ⊗ shape k) C ≫
    mapSpace.precomp (productIso P k).hom (ofIndex C) ≫ toCoherentNat _ (ofIndex C) ≫
      HigherCat.coherentNat.postcomp _ (uncurryOfGammaSpaceIso C).inv

/-- The coherent transformation of a map is natural in the represented multi-simplicial set. -/
theorem coherentMap_naturality {k k' : MultiSimplex n} (g : k ⟶ k') :
    mapSpace.precomp (P ◁ shapeMap g) C ≫ coherentMap P C k =
      coherentMap P C k' ≫ HigherCat.coherentNat.precomp
        (Functor.uncurry.obj (ofGammaSpace P) ◁ Functor.whiskerLeft
          (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          ((HigherCat.representableFunctor.{0} n).map g)) _ := by
  simp only [coherentMap, Category.assoc]
  rw [HigherCat.coherentNat.precomp_postcomp, reassoc_of% toCoherentNat_comp_precomp,
    ← Category.assoc, precomp_comp_reindexMap, Category.assoc,
    ← Category.assoc (mapSpace.precomp _ _), ← mapSpace.precomp_comp,
    ← Category.assoc (mapSpace.precomp _ _) (mapSpace.precomp _ _), ← mapSpace.precomp_comp,
    productIso_naturality]

/-- The maps out of products with represented multi-simplicial sets as homotopy coherent
transformations. -/
noncomputable def toCoherent :
    homSpaces P C ⟶ HigherCat.symmMonoidalNUpleFun (ofGammaSpace P) (ofGammaSpace C) where
  app k := coherentMap P C k.unop
  naturality _ _ g := coherentMap_naturality P C g.unop

variable {C}

/-- **The spaces of maps.** For an injectively fibrant `C`, the spaces of maps of the proofs are
weakly equivalent to the official homotopy coherent transformations. -/
theorem isWeakEquivalence_toCoherent (hC : IsInjectivelyFibrant C) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toCoherent P C).app k : (homSpaces P C).obj k ⟶
      (HigherCat.symmMonoidalNUpleFun (ofGammaSpace P) (ofGammaSpace C)).obj k) := by
  have h₁ : IsIso (mapSpace.precomp (productIso P k.unop).hom (ofIndex C)) :=
    Iso.isIso_hom (mapSpace.isoOfIso (productIso P k.unop).symm (ofIndex C))
  have h₂ := fun F => isIso_coherentNat_postcomp F (uncurryOfGammaSpaceIso C).symm
  exact (isWeakEquivalence_iff _).1 ((IsWeakEquivalence.of_isIso (reindexMap _ _ _)).comp
    ((IsWeakEquivalence.of_isIso _).comp
      ((isWeakEquivalence_toCoherentNat _ (hC.comp_equivalence (indexEquivalence n))).comp
        (@IsWeakEquivalence.of_isIso _ _ _ (h₂ _)))))

end Published3.Links.FunctorSpaces
