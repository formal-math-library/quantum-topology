/-
The unit as a half-braided object is the image of the unit of a Drinfeld centre.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# The half-braiding of the unit and the Drinfeld centre

A half-braiding of the unit whose right unitors are 1-morphisms of the centre is the half-braiding
of the image of the unit of a Drinfeld centre.

## Main result

* `FurtherProofs.EmergentFermions.exists_isEquivalence_unitBraided`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherNotions.UnitUnique
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open SymBicatGeneral (isEquivalence_tensorHom isEquivalence_pseudofunctor_map)

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Natural and monoidal cells over two equivalences with one source differ by such cells. -/
private theorem exists_cells_factor {S : TensorAssociator D} {a a' a'' : D} {h : BraidFamily S a}
    {h' : BraidFamily S a'} {h'' : BraidFamily S a''} {n : FamilySquares S h}
    {n' : FamilySquares S h'} {n'' : FamilySquares S h''} {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} {R'' : ∀ x y, MonoidalityCell S h'' x y}
    {f : a ⟶ a'} {q : a ⟶ a''} {γ : CellOver S h h' f} {κ : CellOver S h h'' q}
    (hf : Bicategory.IsEquivalence f) (hq : Bicategory.IsEquivalence q) (hn : CellNatural n n' γ)
    (hR : CellMonoidal R R' γ) (hn' : CellNatural n n'' κ) (hR' : CellMonoidal R R'' κ) :
    ∃ (g : a' ⟶ a'') (δ : CellOver S h' h'' g), Bicategory.IsEquivalence g ∧
      CellNatural n' n'' δ ∧ CellMonoidal R' R'' δ := by
  have hf' := fun x => hf.map' (tensorRightBy S x)
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  let i : q ≅ f ≫ f' ≫ q := (λ_ q).symm ≪≫ whiskerRightIso η q ≪≫ α_ _ _ _
  have hi : CellCompatible κ κ (i.hom ≫ i.inv) := by
    rw [i.hom_inv_id]
    exact CellCompatible.id _
  have hg : Bicategory.IsEquivalence (f' ≫ q) := .comp ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩ hq
  have hfg : Bicategory.IsEquivalence (f ≫ f' ≫ q) := .comp ⟨f', ⟨η⟩, ⟨ε⟩⟩ hg
  obtain ⟨δ, hδ⟩ := exists_compCell_eq hf' γ (retractCell κ i.inv_hom_id hi)
  exact ⟨_, δ, hg, cellNatural_of_compCell hg hfg hn
    (hδ ▸ CellNatural.retractCell i.inv_hom_id hi hn'), cellMonoidal_of_compCell hg hfg hR
    (hδ ▸ CellMonoidal.retractCell i.inv_hom_id hi hR')⟩

variable {MD : MonoidalBicategory D} {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
  {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}

/-- **The unit with its half-braiding is the image of the unit of a Drinfeld centre.** -/
theorem exists_isEquivalence_unitBraided (U : CentreUnit MD) (hK : K.IsDrinfeldCentre) :
    ∃ p : unitBraided U ⟶ (toHalfBraided K).obj MZ.tensorUnit.unit,
      Bicategory.IsEquivalence p := by
  obtain ⟨b, f, e, he⟩ := hK.exists_equivalence MD.tensorUnit.unit U.braiding
  have hf : Bicategory.IsEquivalence f.hom := he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  let c := MZ.tensorUnit.unit
  let E := appEquivalence K.χ (c, b)
  have hn : CellNatural (tensorFamilySquares (K.halfBraiding c).squares (K.halfBraiding b).squares)
      (tensorFamilySquares (K.halfBraiding c).squares U.braiding.squares)
      (tensorCell (idCell (K.halfBraiding c).app) f.cell) :=
    cellNatural_tensorCell (cellNatural_idCell _) f.natural
  have hR := CellMonoidal.tensorCell MD.pentagonator
    (cellMonoidal_idCell (K.halfBraiding c).monoidality) f.monoidal
  have hR' := U.right_monoidal (K.halfBraiding c)
  obtain ⟨g, δ, hg, hδ, hδ'⟩ := exists_cells_factor ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
    ((isEquivalence_tensorHom MD.toTensorAssociator (.id _) hf).comp
      (isEquivalence_rApp MD.tensorUnit _)) (K.tensorLift_natural c b) (K.tensorLift_monoidal c b)
    (CellNatural.compCell hn (U.right_natural (K.halfBraiding c))) (CellMonoidal.compCell hR hR')
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below (X := (toHalfBraided K).obj b)
    (Y := unitBraided U) f hf
  obtain ⟨l, ⟨η'⟩, ⟨ε'⟩⟩ := isEquivalence_lApp MZ.tensorUnit b
  exact ⟨_, .comp ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩ (.comp (isEquivalence_pseudofunctor_map
    (toHalfBraided K) ⟨_, ⟨ε'.symm⟩, ⟨η'.symm⟩⟩) (isEquivalence_of_below
      (X := (toHalfBraided K).obj (MZ.tensorObj c b)) (Y := (toHalfBraided K).obj c)
      ⟨g, δ, hδ, hδ'⟩ hg))⟩

end FurtherProofs.EmergentFermions

end
