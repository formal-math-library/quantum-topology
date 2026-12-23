/-
1-morphisms of the centre commute with the marks.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.InverseCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkOf

/-!
# 1-morphisms of the centre commute with the marks

The marks of half-braided objects are inverse to squares of their half-braidings. So the 1-morphisms
of the centre commute with the marks of their source and target.

## Main result

* `FurtherProofs.EmergentFermions.IsMarkOf.cellsCommute`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

/-- Tensoring with the unit on the right is surjective on 2-morphisms. -/
theorem exists_rightMap₂_unit {a b : D} {f g : a ⟶ b}
    (θ : MD.tensorHom f (𝟙 MD.tensorUnit.unit) ⟶ MD.tensorHom g (𝟙 MD.tensorUnit.unit)) :
    ∃ η : f ⟶ g, rightMap₂ (S := MD.toTensorAssociator) η MD.tensorUnit.unit = θ := by
  have : ((Pseudofunctor.id D).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  let P := (Prod.sectL D MD.tensorUnit.unit).toPseudofunctor.comp MD.tensor
  have : (P.mapFunctor a b).IsEquivalence :=
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.rightUnitor a b
  exact (P.mapFunctor a b).map_surjective θ

variable {U : CentreUnit MD} {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
  {x y : D} {h : BraidFamily MD.toTensorAssociator x}
  {h' : BraidFamily MD.toTensorAssociator y} {n : FamilySquares MD.toTensorAssociator h}
  {n' : FamilySquares MD.toTensorAssociator h'} {κ : CellAt U.braiding.app U.braiding.app s x}
  {κ' : CellAt U.braiding.app U.braiding.app s y}

/-- **1-morphisms of the centre commute with the marks.** -/
theorem IsMarkOf.cellsCommute (hκ : IsMarkOf n κ) (hκ' : IsMarkOf n' κ') {f : x ⟶ y}
    {γ : CellOver MD.toTensorAssociator h h' f} (hγ : CellNatural n n' γ) :
    CellsCommute U.braiding.squares U.braiding.squares f κ κ' := by
  obtain ⟨e, he⟩ := hκ
  obtain ⟨e', he'⟩ := hκ'
  exact cellsCommute_of_inverseSquares exists_rightMap₂_unit he he' hγ

end FurtherProofs.EmergentFermions

end
