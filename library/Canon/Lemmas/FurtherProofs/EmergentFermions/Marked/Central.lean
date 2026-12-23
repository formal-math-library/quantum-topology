/-
Central homomorphisms restrict to the marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ExistsMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitComparison

/-!
# Central homomorphisms to the marked objects

Let `s` be an involution of the unit. A half-braiding of `x` gives `x` a mark, the 1-morphisms of
the centre commute with these marks, and a central homomorphism restricts to the marked objects.

* `FurtherProofs.EmergentFermions.IsMarkOf.admits`: the half-braiding of a marked object.
* `FurtherProofs.EmergentFermions.exists_lifts_marked`: the restriction.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}

/-- A half-braiding passes marked objects by 1-morphisms that commute with the marks. -/
theorem IsMarkOf.admits {x : D} {h : TwoHalfBraiding MD x} {κ : (marked μ).Mark x}
    (hκ : IsMarkOf h.squares κ.1) : (marked μ).Admits ⟨x, κ⟩ h where
  mem _ := hκ.cellsCommute_app (exists_cellsPaste _ _ _ _).choose_spec
    (exists_cellsPaste _ _ _ _).choose_spec
  inv_mem _ e he := CellsCommute.inv (e := e) (he ▸ hκ.cellsCommute_app
    (exists_cellsPaste _ _ _ _).choose_spec (exists_cellsPaste _ _ _ _).choose_spec)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} (K : CentralHomomorphism Br MD)

variable (μ) in
/-- **Central homomorphisms restrict to the marked objects.** -/
theorem exists_lifts_marked : ∃ m : ∀ z, (marked μ).Mark (K.obj z), (marked μ).Lifts K m ∧
    ∀ z, IsMarkOf (K.halfBraiding z).squares (m z).1 := by
  choose κ hκ hm using fun z => exists_isInvolutive_isMarkOf μ (K.halfBraiding z)
  let m z : (marked μ).Mark (K.obj z) := ⟨κ z, hκ z⟩
  have hχ (y z : Z) : (marked μ).Mem ((marked μ).tensorMark (m y) (m z)) (m (MZ.tensorObj y z))
      (K.χ.hom.app (y, z)) :=
    ((hm y).tensor (hm z) (exists_cellsPaste _ _ _ _).choose_spec).cellsCommute (hm _)
      (K.tensorLift_natural y z)
  have hι : (marked μ).Mem (marked μ).unitMark (m MZ.tensorUnit.unit) K.ι.hom :=
    (hm _).cellsCommute_ι K (exists_unitCellAt (unitBraided U) (unitBraided U) s).choose_spec.1
  exact ⟨m, ⟨⟨fun f => (hm _).cellsCommute (hm _) (K.cell_natural f), hχ,
    fun y z => CellsCommute.inv (e := appEquivalence K.χ (y, z)) (hχ y z), hι,
    CellsCommute.inv (e := K.ι) hι⟩, fun z => IsMarkOf.admits (hm z)⟩, hm⟩

end FurtherProofs.EmergentFermions
