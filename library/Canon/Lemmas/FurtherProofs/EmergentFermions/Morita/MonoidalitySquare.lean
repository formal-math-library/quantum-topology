/-
The squares of half-braidings with composites.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorSquare

/-!
# Squares of half-braidings with composites

Let the endofunctors of a module 2-category act on it by evaluation. For a family of module
transformations with monoidality cells, the square of the transformation at a composite is pasted
from those at the factors.

* `FurtherProofs.EmergentFermions.actionSquare_splitIso`: the square at a composite.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation assocTransformationInv
  assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The reading of a monoidality cell as a composite. -/
theorem core_splitLeg {o p q : Q} {H : o ⟶ q} {F f : o ⟶ p} {G g : p ⟶ q} (e : F ≅ f) (e' : G ≅ g)
    (R : 𝟙 o ≫ H ≫ 𝟙 q ≅ F ≫ 𝟙 p ≫ G) {r : G ⟶ g} (hr : r = e'.hom) :
    (((λ_ (H ≫ 𝟙 q) ≪≫ ρ_ H).inv ≫ R.hom) ≫ e.hom ▷ (𝟙 p ≫ G) ≫ f ◁ 𝟙 p ◁ r) ≫
        (whiskerLeftIso f (λ_ g)).hom =
      ((ρ_ _).symm ≪≫ (λ_ _).symm ≪≫ R ≪≫ readComp e (readComp (Iso.refl _) e') ≪≫
        whiskerLeftIso _ (λ_ _)).hom := by
  subst hr
  simp [readComp]

/-- Regrouping a composite of four 2-morphisms. -/
theorem core_regroup {p q : Q} {f₀ f₁ f₂ f₃ f₄ : p ⟶ q} {a : f₀ ⟶ f₁} {b : f₁ ⟶ f₂} {c : f₂ ⟶ f₃}
    {d : f₃ ⟶ f₄} {x : f₀ ⟶ f₄} (h : ((a ≫ b) ≫ c) ≫ d = x) : (a ≫ b) ≫ c ≫ d = x := by
  rw [← h, Category.assoc (a ≫ b)]

/-- The image of a composite of four 2-morphisms. -/
theorem core_mapFour {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {p q : P}
    {f₀ f₁ f₂ f₃ f₄ : p ⟶ q} {a : f₀ ⟶ f₁} {b : f₁ ⟶ f₂} {c : f₂ ⟶ f₃} {d : f₃ ⟶ f₄}
    {x : f₀ ⟶ f₄} (h : ((a ≫ b) ≫ c) ≫ d = x) :
    (F.map₂ a ≫ F.map₂ b) ≫ F.map₂ c ≫ F.map₂ d = F.map₂ x := by
  simp only [← h, F.map₂_comp, Category.assoc]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Y Z : LinearModuleEnd k (evalModule k A)}
  {h : BraidFamily (OppEnd.monoidal k (evalModule k A)).toTensorAssociator P}

/-- **The square at a composite is pasted from those at the factors**, along the monoidality
cell. -/
theorem actionSquare_splitIso
    (R : MonoidalityCell (OppEnd.monoidal k (evalModule k A)).toTensorAssociator h Y Z)
    (G : LinearModuleEnd k A) (m : M) :
    LegsComm
      (whiskerLeftIso _ (assocχIso P.1 Z.1 Y.1 G m) ≪≫
        actionSquare (h ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Z)).hom G m ≪≫
          whiskerRightIso (assocχIso Z.1 Y.1 P.1 G m) _)
      (whiskerRightIso (G.1.mapComp ((h Y).hom.trans.app (Z.1.obj m))
          (Y.1.map ((h Z).hom.trans.app m))) _ ≪≫
        sqVPaste (actionSquare (preTransformation Z.1 (h Y).hom) G m)
          (actionSquare (postTransformation (h Z).hom Y.1) G m ≪≫
            whiskerRightIso (assocχIso Z.1 P.1 Y.1 G m) _))
      (G.1.map₂ (splitIso k (evalModule k A) R m).hom)
      (splitIso k (evalModule k A) R (G.1.obj m)).hom := by
  have h₁ := actionSquare_betweenAssoc Z.1 Y.1 P.1 P.1 Z.1 Y.1
    (h ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Z)).hom G m
  have h₂ := (isModuleModification_iff _).1 R.hom.hom.2 G m
  let T := whiskerRightIso (tensorRightIso (h Y) Z) (assocTransformationInv Z.1 P.1 Y.1 ≫
      ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (h Z)).hom) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tensorLeftIso Y (h Z)))
  have h₃ := (isModuleModification_iff _).1 T.hom.2 G m
  have h₄ := actionSquare_aroundAssoc Z.1 P.1 Y.1 (preTransformation Z.1 (h Y).hom)
    (postTransformation (h Z).hom Y.1) G m
  have e : ∀ m : M, _ := fun m ↦ core_splitLeg (Q := M)
    (OppEnd.readRight k (evalModule k A) (h Y) Z m) (OppEnd.readLeft k (evalModule k A) Y (h Z) m)
    (cellIso k (evalModule k A) R m) (tensorLeftIso_hom_app Y (h Z) m)
  exact (((LegsComm.inv (B := M) (G.1.map₂Iso _) _ h₁).comp h₂).comp (h₃.comp h₄)).of_eq
    (core_mapFour (P := M) (Q := M) G.1.toPseudofunctor (e m))
    (core_regroup (Q := M) (e (G.1.obj m)))

end FurtherProofs.EmergentFermions

end
