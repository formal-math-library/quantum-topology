/-
The cells at the unit over an involution, and cells that paste to involutive ones, are involutive.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CompositeCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingUnit

/-!
# Involutive cells from pastings

Let `s` be an endomorphism of a half-braided object with `s ≫ s` isomorphic to the identity. The
identity cells give natural and monoidal cells over `s ≫ s`, and the involutive cells are those
whose composites with themselves are these cells. So the cell at the unit is involutive, and a cell
that is pasted with an involutive one to an involutive one is involutive.

* `FurtherProofs.EmergentFermions.isInvolutive_unitCellAt`: the cell at the unit.
* `FurtherProofs.EmergentFermions.IsInvolutive.of_cellsPaste`: pasted cells.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} (μ : s ≫ s ≅ 𝟙 X.obj)

/-- There are natural and monoidal cells over `s ≫ s` that are the composites of the involutive
cells with themselves. -/
theorem exists_cells_comp_self :
    ∃ κ : CellOver MD.toTensorAssociator X.braiding.app X.braiding.app (s ≫ s),
      CellNatural X.braiding.squares X.braiding.squares κ ∧
        CellMonoidal X.braiding.monoidality X.braiding.monoidality κ ∧
          ∀ {y : D} (γ : CellAt X.braiding.app X.braiding.app s y),
            IsInvolutive μ γ ↔ κ y = compCellAt γ γ := by
  have he : CellCompatible (idCell X.braiding.app) (idCell X.braiding.app) (μ.inv ≫ μ.hom) :=
    μ.inv_hom_id ▸ .id _
  refine ⟨retractCell (idCell X.braiding.app) μ.hom_inv_id he,
    CellNatural.retractCell μ.hom_inv_id he (cellNatural_idCell X.braiding.squares),
    CellMonoidal.retractCell μ.hom_inv_id he (cellMonoidal_idCell X.braiding.monoidality),
    fun {y} γ => ?_⟩
  have h₁ := cellCompatible_section μ.hom_inv_id he y
  have : IsIso (leftMap₂ (S := MD.toTensorAssociator) y μ.hom) :=
    inferInstanceAs (IsIso ((tensorLeftBy MD.toTensorAssociator y).map₂ μ.hom))
  rw [IsInvolutive, h₁, cancel_mono]
  exact ⟨fun h => Iso.ext h, congrArg Iso.hom⟩

/-- **The cell at the unit is involutive.** -/
theorem isInvolutive_unitCellAt
    {ε : CellAt X.braiding.app X.braiding.app s MD.tensorUnit.unit}
    {η : CellAt X.braiding.app X.braiding.app s
      (MD.tensorObj MD.tensorUnit.unit MD.tensorUnit.unit)}
    (h : CellsPaste X.braiding.monoidality X.braiding.monoidality ε ε η)
    (hη : CellsCommute X.braiding.squares X.braiding.squares (MD.tensorUnit.lApp _) η ε) :
    IsInvolutive μ ε := by
  obtain ⟨κ, hκ, hκ', hμ⟩ := exists_cells_comp_self μ
  exact (hμ ε).2 (unitCellAt_unique (hκ' _ _) (hκ _) (h.compCellAt h) (hη.compCellAt hη))

variable {μ}

/-- A cell that is pasted with an involutive cell at `x` to an involutive one is involutive, when
tensoring with `x` is an equivalence on 1-morphisms. -/
theorem IsInvolutive.of_cellsPaste {x y : D} {γ : CellAt X.braiding.app X.braiding.app s x}
    {δ : CellAt X.braiding.app X.braiding.app s y}
    {ε : CellAt X.braiding.app X.braiding.app s (MD.tensorObj x y)}
    (hx : ((tensorLeftBy MD.toTensorAssociator x).mapFunctor (MD.tensorObj X.obj y)
      (MD.tensorObj y X.obj)).IsEquivalence)
    (hγ : IsInvolutive μ γ) (hε : IsInvolutive μ ε)
    (h : CellsPaste X.braiding.monoidality X.braiding.monoidality γ δ ε) : IsInvolutive μ δ := by
  obtain ⟨κ, -, hκ, hμ⟩ := exists_cells_comp_self μ
  have h₁ : CellsPaste X.braiding.monoidality X.braiding.monoidality (κ x) (κ y) (κ _) := hκ x y
  rw [(hμ γ).1 hγ, (hμ ε).1 hε] at h₁
  exact (hμ δ).2 (h₁.right_unique hx (h.compCellAt h))

end FurtherProofs.EmergentFermions
