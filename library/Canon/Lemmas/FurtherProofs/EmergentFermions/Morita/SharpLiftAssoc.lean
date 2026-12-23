/-
The cells over the comparison of tensor products are compatible with associativity.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpLiftReadings
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmega

/-!
# The comparison of tensor products of half-braided objects is associative

The two ways to compare three half-braided endofunctors carry cells over the half-braidings. The
associativity cell of the comparison is compatible with them.

* `FurtherProofs.EmergentFermions.sharpLift_assoc`: compatibility.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A composite of readings reads as what is between them. -/
theorem core_readsBetween {D : Type u₂} [Bicategory.{w₂, v₂} D] {a b : D} {f f' g g' : a ⟶ b}
    (e : f ≅ f') (t : f' ≅ g') (d : g ≅ g') {i : 𝟙 a ≅ 𝟙 a} (hi : i = Iso.refl _) :
    Reads (e ≪≫ t ≪≫ (λ_ g ≪≫ d).symm).hom e (readComp i d) (t.hom ≫ (λ_ g').inv) := by
  subst hi
  simp [Reads, readComp]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- **The cells over the comparison are compatible with associativity.** -/
theorem sharpLift_assoc (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)) : CellCompatible
    (HigherFusion.compCell
      (HigherFusion.tensorCell (sharpLift L X Y) (idCell (sharpBraiding Z).app))
      (HigherFusion.compCell (sharpLift L (L.tensor.obj (X, Y)) Z)
        (sharpCell (L.assocHom.app ((X, Y), Z)))))
    (HigherFusion.compCell
      (associatorCell (OppEnd.monoidal k (evalModule k A)).pentagonator (sharpBraiding X).app
        (sharpBraiding Y).app (sharpBraiding Z).app)
      (HigherFusion.compCell
        (HigherFusion.tensorCell (idCell (sharpBraiding X).app) (sharpLift L Y Z))
        (sharpLift L X (L.tensor.obj (Y, Z)))))
    (sharpOmega L X Y Z).hom := by
  refine OppEnd.cellCompatible_of_overCell k (evalModule k A) fun T m ↦ ?_
  have l := readsOver_compCell _ _ T m (readsOver_sharpLift_idCell L X Y Z T m)
    (readsOver_sharpLift_assoc L X Y Z T m)
  have r := readsOver_compCell _ _ T m (readsOver_associatorCell k (evalModule k A)
    (sharpBraiding X).app (sharpBraiding Y).app (sharpBraiding Z).app T m)
    (readsOver_compCell _ _ T m (readsOver_idCell_sharpLift L X Y Z T m)
      (readsOver_sharpLift_tensor L X Y Z T m))
  exact overCell_of_readsOver (P := M) (D := M) (F := T.1.toPseudofunctor) l r
    (core_readsBetween (D := M) _ (sharpTripleApp X Y Z (T.1.obj m)) _ rfl)
    (core_readsBetween (D := M) _ (sharpTripleApp X Y Z m) _ rfl)
    (OverCell.comp (F := T.1.toPseudofunctor) (overCell_exchangedTriple X Y Z T.1 m)
      (OverCell.leftUnitor_inv (F := T.1.toPseudofunctor) _))

end FurtherProofs.EmergentFermions

end
