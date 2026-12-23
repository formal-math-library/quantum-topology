/-
The Drinfeld centre of a fusion 2-category is that of its dual.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftHom

/-!
# The Drinfeld centres of the endofunctors and of the commutant

Half-braided endofunctors of a module 2-category `M` are half-braided module 2-functors over the
endofunctors of `M`. If the acting 2-category is its double commutant, this is an equivalence from
the Drinfeld centre of the endofunctors to that of the commutant.

* `FurtherNotions.FusionTwo.sharpHalfBraided`: the pseudofunctor between the Drinfeld centres.
* `FurtherNotions.FusionTwo.isBiequivalence_sharpHalfBraided`: it is an equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Half-braided endofunctors as half-braided module 2-functors over the endofunctors. -/
def sharpHalfBraided : HalfBraided (LinearModuleEnd.monoidal k A) ⥤ᵖ
    HalfBraided (OppEnd.monoidal k (evalModule k A)) where
  obj X := ⟨sharpObj X, sharpBraiding X⟩
  map {X X'} f := (sharpLifting X X').obj f
  map₂ {X X'} _ _ η := (sharpLifting X X').map η
  map₂_id {X X'} f := (sharpLifting X X').map_id f
  map₂_comp {X X'} _ _ _ η θ := (sharpLifting X X').map_comp η θ
  mapId X := HalfBraided.isoMk (X := ⟨_, sharpBraiding X⟩) (Y := ⟨_, sharpBraiding X⟩)
    (sharp.mapId X) (sharpCell_id X)
  mapComp {X _ Z} f g := HalfBraided.isoMk (X := ⟨_, sharpBraiding X⟩) (Y := ⟨_, sharpBraiding Z⟩)
    (sharp.mapComp f g) (sharpCell_comp f g)
  map₂_whisker_left f _ _ η := Subtype.ext (sharp.map₂_whisker_left f η)
  map₂_whisker_right η h := Subtype.ext (sharp.map₂_whisker_right η h)
  map₂_associator f g h := Subtype.ext (sharp.map₂_associator f g h)
  map₂_left_unitor f := Subtype.ext (sharp.map₂_left_unitor f)
  map₂_right_unitor f := Subtype.ext (sharp.map₂_right_unitor f)

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- **The Drinfeld centre of the endofunctors is that of the commutant.** -/
theorem isBiequivalence_sharpHalfBraided (hc : (comm k A).IsBiequivalence) :
    (sharpHalfBraided k A).IsBiequivalence :=
  ⟨fun X ↦ ⟨restHalfBraided X, exists_equivalence_restHalfBraided X hc⟩,
    fun X X' ↦ isEquivalence_sharpLifting hc X X'⟩

end FurtherNotions.FusionTwo

end
