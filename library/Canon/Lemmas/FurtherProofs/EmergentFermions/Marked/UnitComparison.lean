/-
The unit comparison of a central homomorphism commutes with the marks.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitPasting

/-!
# The unit comparison commutes with the marks

Let `K` be a central homomorphism and let `J` be the unit of its source. The mark of `K J`, carried
to the unit `I` along the unit comparison `I ⟶ K J`, is idempotent: pasted with itself it gives
itself along `I ⊗ I ⟶ I`. So it is the cell at the unit with which the left unitors commute.

* `FurtherProofs.EmergentFermions.IsMarkOf.cellsCommute_ι`
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
  {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} (K : CentralHomomorphism Br MD)

/-- **The unit comparison of a central homomorphism commutes with the marks.** -/
theorem IsMarkOf.cellsCommute_ι
    {κ : CellAt U.braiding.app U.braiding.app s (K.obj MZ.tensorUnit.unit)}
    (hκ : IsMarkOf (K.halfBraiding MZ.tensorUnit.unit).squares κ)
    {ε : CellAt U.braiding.app U.braiding.app s MD.tensorUnit.unit}
    (hε : ∀ {γ : CellAt U.braiding.app U.braiding.app s MD.tensorUnit.unit}
      {δ : CellAt U.braiding.app U.braiding.app s
        (MD.tensorObj MD.tensorUnit.unit MD.tensorUnit.unit)},
      CellsPaste U.braiding.monoidality U.braiding.monoidality ε γ δ →
        CellsCommute U.braiding.squares U.braiding.squares
          (MD.tensorUnit.lApp MD.tensorUnit.unit) δ γ) :
    CellsCommute U.braiding.squares U.braiding.squares K.ι.hom ε κ := by
  let J := MZ.tensorUnit.unit
  let V := MD.tensorUnit
  let X := unitBraided U
  obtain ⟨κ', hκ'⟩ := exists_cellsCommute (X := X) (X' := X) K.ι κ
  obtain ⟨p, hp⟩ := exists_cellsPaste U.braiding.monoidality U.braiding.monoidality κ κ
  obtain ⟨p', hp'⟩ := exists_cellsPaste U.braiding.monoidality U.braiding.monoidality κ' κ'
  obtain ⟨q, hq⟩ := exists_cellsPaste U.braiding.monoidality U.braiding.monoidality ε κ'
  have h₁ := (hκ.tensor hκ hp).cellsCommute hκ
    (CellNatural.compCell (K.tensorLift_natural J J) (K.cell_natural (MZ.tensorUnit.lApp J)))
  have h₂ := (CellsCommute.tensor (X := X) (X' := X) hκ' hκ' hp' hp).comp h₁
  have h₃ := CellsCommute.comp (X := X) (X' := X) (hε hq) hκ'
  let i : V.lApp V.unit ≫ K.ι.hom ≅ MD.tensorHom K.ι.hom K.ι.hom ≫ K.χ.hom.app (J, J) ≫
      K.map (MZ.tensorUnit.lApp J) :=
    (V.lNat K.ι.hom).symm ≪≫ whiskerLeftIso _ (K.γ J) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator MD.tensor (𝟙 V.unit) K.ι.hom K.ι.hom (𝟙 (K.obj J)) ≪≫
        MD.tensorHomIso (λ_ K.ι.hom) (ρ_ K.ι.hom)) _
  have hi : Bicategory.IsEquivalence (V.lApp V.unit ≫ K.ι.hom) :=
    (Bicategory.isEquivalence_app V.leftUnitor V.unit).comp ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
  have h₄ : q = p' := CellsCommute.source_unique (X := X) (X' := X) hi h₃ (h₂.of_iso i.symm)
  have h₅ : ε = κ' := CellsPaste.left_unique (X := X) (X' := X) (h₄ ▸ hq) hp'
  exact h₅ ▸ hκ'

end FurtherProofs.EmergentFermions
end
