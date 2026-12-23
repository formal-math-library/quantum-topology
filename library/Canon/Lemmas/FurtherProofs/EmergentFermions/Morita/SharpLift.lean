/-
The comparison of tensor products for half-braided endofunctors is one of half-braided objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Lifting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergeLiftLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorComparison

/-!
# The cells over the comparison of tensor products

Half-braided endofunctors are module 2-functors over the endofunctors, with half-braidings. The
comparison of the composite of two of them with the tensor product is that with the tensor product
in the other order, followed by the braiding. Both commute with the half-braidings, and so does the
comparison.

* `FurtherProofs.EmergentFermions.cellCompatible_pasteNat`: pasted squares between cells.
* `FurtherProofs.EmergentFermions.sharpLift`: the cells over the comparison.
* `FurtherProofs.EmergentFermions.sharpLift_natural`,
  `FurtherProofs.EmergentFermions.sharpLift_monoidal`: naturality and monoidality.
* `FurtherProofs.EmergentFermions.sharpLift_square`: 1-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Pasted squares are compatible with cells if the squares are. -/
theorem cellCompatible_pasteNat {D : Type u₁} [Bicategory.{w₁, v₁} D] {S : TensorAssociator D}
    {a₁ a₂ a₃ b₁ b₂ b₃ : D} {h₁ : BraidFamily S a₁} {h₂ : BraidFamily S a₂} {h₃ : BraidFamily S a₃}
    {k₁ : BraidFamily S b₁} {k₂ : BraidFamily S b₂} {k₃ : BraidFamily S b₃} {u : a₁ ⟶ b₁}
    {v : a₂ ⟶ b₂} {w : a₃ ⟶ b₃} {x : a₁ ⟶ a₂} {y : a₂ ⟶ a₃} {x' : b₁ ⟶ b₂} {y' : b₂ ⟶ b₃}
    {γu : CellOver S h₁ k₁ u} {γv : CellOver S h₂ k₂ v} {γw : CellOver S h₃ k₃ w}
    {δx : CellOver S h₁ h₂ x} {δy : CellOver S h₂ h₃ y} {δx' : CellOver S k₁ k₂ x'}
    {δy' : CellOver S k₂ k₃ y'} {σ : u ≫ x' ≅ x ≫ v} {τ : v ≫ y' ≅ y ≫ w}
    (hσ : CellCompatible (HigherFusion.compCell γu δx') (HigherFusion.compCell δx γv) σ.hom)
    (hτ : CellCompatible (HigherFusion.compCell γv δy') (HigherFusion.compCell δy γw) τ.hom) :
    CellCompatible (HigherFusion.compCell γu (HigherFusion.compCell δx' δy'))
      (HigherFusion.compCell (HigherFusion.compCell δx δy) γw)
      (CategoryTheory.Bicategory.pasteNat σ τ).hom :=
  CellCompatible.comp (CellCompatible.symm (e := α_ u x' y') (cellCompatible_associator γu δx' δy'))
    (CellCompatible.comp (Descent.cellCompatible_whiskerRight hσ δy')
      (CellCompatible.comp (cellCompatible_associator δx γv δy')
        (CellCompatible.comp (Descent.cellCompatible_whiskerLeft δx hτ)
          (CellCompatible.symm (e := α_ x y w) (cellCompatible_associator δx δy γw)))))

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The image of a square of half-braided endofunctors is compatible with the cells. -/
theorem sharpCell_mapSquare {X₁ X₂ X₃ X₄ : HalfBraided (LinearModuleEnd.monoidal k A)}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₄} {f' : X₁ ⟶ X₃} {g' : X₃ ⟶ X₄} (σ : f ≫ g ≅ f' ≫ g') :
    CellCompatible (HigherFusion.compCell (sharpCell f) (sharpCell g))
      (HigherFusion.compCell (sharpCell f') (sharpCell g')) (sharp.mapSquare σ).hom :=
  CellCompatible.comp (CellCompatible.symm (e := sharp.mapComp f g) (sharpCell_comp f g))
    (CellCompatible.comp (sharpCell_map₂ σ.hom) (sharpCell_comp f' g'))

variable (L : CentreLaws (LinearModuleEnd.monoidal k A))

section Cells

variable (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- **The cells over the comparison of tensor products.** -/
def sharpLift : CellOver (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
    (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app)
    (sharpBraiding (L.tensor.obj (X, Y))).app ((sharpTensor L).app (X, Y)) :=
  HigherFusion.compCell (mergeLift L X Y) (sharpCell (L.braidApp Y X))

/-- The cells over the comparison are natural in the module 2-functor. -/
theorem sharpLift_natural : CellNatural
    (tensorFamilySquares (sharpBraiding X).squares (sharpBraiding Y).squares)
    (sharpBraiding (L.tensor.obj (X, Y))).squares (sharpLift L X Y) :=
  CellNatural.compCell (mergeLift_natural L X Y) (sharpCell_natural (L.braidApp Y X))

/-- The cells over the comparison are monoidal in the module 2-functor. -/
theorem sharpLift_monoidal : CellMonoidal
    (tensorMonoidality (OppEnd.monoidal k (evalModule k A)).pentagonator
      (sharpBraiding X).monoidality (sharpBraiding Y).monoidality)
    (sharpBraiding (L.tensor.obj (X, Y))).monoidality (sharpLift L X Y) :=
  CellMonoidal.compCell (mergeLift_monoidal L X Y) (sharpCell_monoidal (L.braidApp Y X))

end Cells

/-- The cells over the comparison are compatible with 1-morphisms of half-braided endofunctors. -/
theorem sharpLift_square {X Y X' Y' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : X ⟶ X')
    (g : Y ⟶ Y') : CellCompatible
    (HigherFusion.compCell (HigherFusion.tensorCell (sharpCell f) (sharpCell g))
      (sharpLift L X' Y'))
    (HigherFusion.compCell (sharpLift L X Y) (sharpCell (L.tensor.map (f ×ₘ g))))
    (tensorComparisonNat (S := L.tensorAssociator)
      (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpTensor L) f g).hom :=
  cellCompatible_pasteNat (mergeLift_square L f g) (sharpCell_mapSquare (L.braid.bNat g f))

end FurtherProofs.EmergentFermions

end
