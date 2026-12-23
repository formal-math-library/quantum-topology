/-
Isomorphic half-braidings of an object are equivalent in the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.BraidingIso

/-!
# Isomorphic half-braidings are equivalent

Isomorphisms between the components of two half-braidings of an object which commute with the
naturality squares and the monoidality cells are cells over the identity. So the object with one
half-braiding is equivalent to the object with the other.

* `FurtherProofs.EmergentFermions.BraidingIso.hom`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.BraidingIso

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {a : D}
  {h h' : TwoHalfBraiding MD a} (α : BraidingIso h h')

/-- The cells over the identity. -/
def cell : CellOver MD.toTensorAssociator h.app h'.app (𝟙 a) := fun x =>
  whiskerLeftIso _ (α.app x).symm ≪≫ idCell h.app x

theorem cellNatural : CellNatural h.squares h'.squares α.cell := fun {x x'} g =>
  (SquareComm.whiskerLeft (MD.tensorInterchange (𝟙 a) g).symm
    (SquareComm.inv (α.app x) (α.app x') (α.natural g))).comp (cellNatural_idCell h.squares g)

theorem cellMonoidal : CellMonoidal h.monoidality h'.monoidality α.cell := fun x y => by
  have e (x : D) : SquareComm (idCell h.app x) (α.cell x) (𝟙 _) (α.app x).hom := by
    simp [SquareComm, cell]
  have e' : SquareComm (cellAtTensor (idCell h.app) x y) (cellAtTensor α.cell x y) (𝟙 _)
      (α.app (MD.tensorObj x y)).hom := by
    simp [SquareComm, cell, cellAtTensor, whisker_exchange_assoc]
  have h₁ := SquareComm.whiskerLeft (MD.assocNat (𝟙 a) (𝟙 x) (𝟙 y))
    (e'.whiskerRight (MD.assocNat (𝟙 x) (𝟙 y) (𝟙 a)))
  have h₂ := SquareComm.comp (cellMonoidal_idCell h.monoidality x y)
    (((MD.tensorNat_squareComm (e x) (SquareComm.refl (idNat (𝟙 y)))).whiskerRight
      (pasteNat (MD.assocNat (𝟙 x) (𝟙 a) (𝟙 y)) (MD.tensorNat (idNat (𝟙 x)) (idCell h.app y)))).comp
        (((MD.tensorNat_squareComm (SquareComm.refl (idNat (𝟙 x))) (e y)).whiskerLeft
          (MD.assocNat (𝟙 x) (𝟙 a) (𝟙 y))).whiskerLeft (MD.tensorNat (α.cell x) (idNat (𝟙 y)))))
  have hm := α.monoidal x y
  unfold BraidsPaste at hm
  unfold SquareComm at h₁ h₂
  rw [← cancel_epi (_ ◁ (MD.assocApp a x y ◁ (α.app (MD.tensorObj x y)).hom ▷ MD.assocApp x y a)),
    ← whiskerLeft_comp_assoc, hm, reassoc_of% h₁]
  rw [SymBicatGeneral.tensor_map₂_prod_id, SymBicatGeneral.tensor_map₂_prod_id] at h₂
  refine h₂.trans ?_
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- **Isomorphic half-braidings of an object are equivalent** in the centre. -/
def hom : (⟨a, h⟩ : HalfBraided MD) ⟶ ⟨a, h'⟩ := ⟨𝟙 a, α.cell, α.cellNatural, α.cellMonoidal⟩

theorem isEquivalence_hom : Bicategory.IsEquivalence α.hom := isEquivalence_of_below _ (.id a)

end FurtherProofs.EmergentFermions.BraidingIso

end
