import Canon.HigherFusion.GappedBoundary.CatCPresentation

/-!
# Labels of the 2-category `Cat_ℂ` before completion

A presentation of `Cat_ℂ` is a symmetric monoidal complete 2-fold Segal space with labels on its
cells.  The space that one writes down first is neither complete nor symmetric monoidal on the
nose: only its completion is.  This file states what labels on the cells of such a space have to
satisfy, so that their images label the completion.

## Main definitions

* `FurtherProofs.CatC.IsProductFamily`: labelled objects and arrows are products, with their
  symmetry, in a functor out of Segal's category `Γ` that need not be symmetric monoidal.
* `FurtherProofs.CatC.IsLabelling`: labels make the cells of such a functor those of `Cat_ℂ`.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion
open TensorCat (IsHomotopyDiscrete foldMorphism swapMorphism)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow IsSymmetricProduct)

universe w

noncomputable section

namespace FurtherProofs.CatC

/-- Labelled objects and arrows of `A⟨1⟩` are products, with their symmetry, through the span
`A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩`: the relation of `TensorCat.IsSymmetricTensorFamily`, without the
condition that `A` is symmetric monoidal. -/
def IsProductFamily {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (A.obj (1 : ℕ)).Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj) : Prop :=
  IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map foldMorphism))
    (hoCat.map (A.map swapMorphism)) (TensorCat.hoCat_map_swapMorphism_segalMorphism_zero A)
    (TensorCat.hoCat_map_swapMorphism_segalMorphism_one A)
    (TensorCat.hoCat_map_swapMorphism_foldMorphism A) l r
    (fun τ => hoCat.mk (F τ)) (fun τ => hoCat.mk (G τ)) (fun τ => hoCat.mk (K τ))
    (fun s => hoCat.homMk (Fm s)) (fun s => hoCat.homMk (Gm s)) (fun s => hoCat.homMk (Km s))
    (fun β => hoCat.homMk (Fb β)) (fun β => hoCat.homMk (Gb β)) (fun β => hoCat.homMk (Kb β))

/-- The product of labelled 2-morphisms is that of natural transformations: the relation of
`HigherFusion.CatCPresentation.IsDeligneMonoidal` in dimension 2, without the condition that `K` is
symmetric monoidal. -/
def IsProductTwo (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 1)
    (one : ∀ {A B : CatCObj}, (A ⟶ B) → (K.obj (1 : ℕ)).Obj)
    (two : ∀ {A B : CatCObj} {F G : A ⟶ B}, (F ⟶ G) →
      ((K.obj (1 : ℕ)).homSpace (one F) (one G)).Obj) : Prop :=
  ∀ τ τ' : CatCProducts,
    IsProductFamily K (T := CatCProductHom τ τ') (S := CatCProductHomTwo)
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun p => one p.1) (fun p => one p.2.1) (fun p => one p.2.2.1)
      (fun s => two s.1.1) (fun s => two s.1.2.1) (fun s => two s.1.2.2)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)

variable (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (obj : CatCObj → (catCCells K).Obj)
  (one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj)
  (two : ∀ {A B : CatCObj} {F G : A ⟶ B},
    (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj)

/-- Labels make the cells of `K` those of `Cat_ℂ`, up to equivalence. The conditions are those of
`HigherFusion.IsDeligneKellyMonoidal`, except that `K` need be neither complete nor symmetric
monoidal, and that labels of equivalent cells are not compared, since they are determined by the
others (`FurtherProofs.CatC.IsLabelling.isDeligneKellyMonoidal`). -/
structure IsLabelling : Prop where
  /-- The identity functor labels the identity 1-morphism. -/
  one_id (A : CatCObj) : hoCat.homMk (one (𝟙 A)) = 𝟙 (hoCat.mk (obj A))
  /-- The identity transformation labels the identity 2-morphism. -/
  two_id {A B : CatCObj} (F : A ⟶ B) : hoCat.homMk (two (𝟙 F)) = 𝟙 (hoCat.mk (one F))
  /-- Composition along objects is that of functors and horizontal composition. -/
  composition (A B C : CatCObj) :
    ∃ (t : (A ⟶ B) × (B ⟶ C) →
        ((catCCells K).compSpace (obj A) (obj B) (obj C)).Obj)
      (a : ∀ p, (hoCat.map ((catCCells K).compFirst _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (one p.1))
      (b : ∀ p, (hoCat.map ((catCCells K).compSecond _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (one p.2))
      (c : ∀ p, (hoCat.map ((catCCells K).compComposite _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (one (p.1 ≫ p.2))),
      ∀ {p q : (A ⟶ B) × (B ⟶ C)} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2),
        ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
          (hoCat.map ((catCCells K).compFirst _ _ _)).map u ≫ (a q).hom =
              (a p).hom ≫ hoCat.homMk (two η) ∧
            (hoCat.map ((catCCells K).compSecond _ _ _)).map u ≫ (b q).hom =
              (b p).hom ≫ hoCat.homMk (two θ) ∧
            (hoCat.map ((catCCells K).compComposite _ _ _)).map u ≫ (c q).hom =
              (c p).hom ≫ hoCat.homMk (two ((η ▷ p.2) ≫ (q.1 ◁ θ)))
  /-- Composition of 2-morphisms is composition of natural transformations. -/
  two_comp {A B : CatCObj} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H) :
    hoCat.homMk (two η) ≫ hoCat.homMk (two θ) = hoCat.homMk (two (η ≫ θ))
  /-- Every object is equivalent to that of a category. -/
  obj_essSurj (x : (catCCells K).Obj) : ∃ A, IsEquivalentObj (catCCells K) (obj A) x
  /-- Every 1-morphism is equivalent to that of a functor. -/
  one_essSurj {A B : CatCObj} (x : ((catCCells K).homSpace (obj A) (obj B)).Obj) :
    ∃ F : A ⟶ B, IsEquivalentObj ((catCCells K).homSpace (obj A) (obj B)) (one F) x
  /-- The classes of 2-morphisms are those of exactly one natural transformation. -/
  two_bijective {A B : CatCObj} (F G : A ⟶ B) :
    Function.Bijective fun η : F ⟶ G => hoCat.homMk (two η)
  /-- The spaces of 2-morphisms are homotopy discrete. -/
  two_discrete {A B : CatCObj} (F G : A ⟶ B) :
    IsHomotopyDiscrete
      (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).core
  /-- The category of vector spaces labels the image of an object of `K⟨0⟩`. -/
  unit : ∃ e : (K.obj (0 : ℕ)).Obj, IsEquivalentObj (catCCells K)
    (objMap (K.map (SegalGamma.unitHom (1 : ℕ))) e) (obj catCVect)
  /-- The product of objects and 1-morphisms is the Deligne–Kelly product. -/
  product : IsProductFamily K (T := CatCProducts) (S := CatCProductHom) (B := CatCExchanges)
    (fun β => β.1) (fun β => ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩)
    (fun τ => obj τ.1) (fun τ => obj τ.2.1) (fun τ => obj τ.2.2.1)
    (fun s => one s.1) (fun s => one s.2.1) (fun s => one s.2.2.1)
    (fun β => one (𝟙 β.1.2.1)) (fun β => one (𝟙 β.1.1)) (fun β => one (𝟙 β.1.2.2.1))
  /-- The product of 2-morphisms is the product of natural transformations. -/
  product_two : IsProductTwo (K ⋙ arrowsFunctor 1)
    (fun {A B} F => objMap (homSpaceArrow _ (obj A) (obj B)) (one F))
    (fun {A B} {_ _} η => objMap (homSpaceMap (homSpaceArrow _ (obj A) (obj B)) _ _) (two η))

end FurtherProofs.CatC

end
