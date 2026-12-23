/-
The cells at the unit over a 1-morphism between half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingAssociator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitPasting

/-!
# The cell at the unit

Over a 1-morphism between two half-braided objects there is exactly one cell at the unit whose
pasting with itself corresponds to it along the unitor. Pasted with the other cells it corresponds
to them along both unitors.

## Main results

* `FurtherProofs.EmergentFermions.exists_unitCellAt`: the cell at the unit.
* `FurtherProofs.EmergentFermions.unitCellAt_unique`: its uniqueness.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X X' : HalfBraided MD}
  {s : X.obj ⟶ X'.obj}

variable (X X' s) in
/-- There is a cell at the unit. -/
theorem nonempty_cellAt_unit :
    Nonempty (CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit) := by
  obtain ⟨e⟩ := nonempty_app_lApp_iso X.braiding
  obtain ⟨e'⟩ := nonempty_app_lApp_iso X'.braiding
  obtain ⟨g, ⟨η⟩, ⟨θ⟩⟩ := Bicategory.isEquivalence_app MD.tensorUnit.leftUnitor X'.obj
  exact ⟨(whiskerRightIsoEquiv η θ _ _).symm (α_ _ _ _ ≪≫ whiskerLeftIso _ e' ≪≫
    MD.tensorUnit.rNat s ≪≫ whiskerRightIso e.symm s ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (MD.tensorUnit.lNat s).symm ≪≫ (α_ _ _ _).symm)⟩

variable (X X' s) in
/-- **The cell at the unit.** -/
theorem exists_unitCellAt : ∃ ε : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit,
    (∀ {y : D} {γ : CellAt X.braiding.app X'.braiding.app s y}
      {δ : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj MD.tensorUnit.unit y)},
      CellsPaste X.braiding.monoidality X'.braiding.monoidality ε γ δ →
        CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp y) δ γ) ∧
    ∀ {y : D} {γ : CellAt X.braiding.app X'.braiding.app s y}
      {δ : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj y MD.tensorUnit.unit)},
      CellsPaste X.braiding.monoidality X'.braiding.monoidality γ ε δ →
        CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.rApp y) δ γ := by
  have hl (y : D) : Bicategory.IsEquivalence (MD.tensorUnit.lApp y) :=
    Bicategory.isEquivalence_app MD.tensorUnit.leftUnitor y
  have hr (y : D) : Bicategory.IsEquivalence (MD.tensorUnit.rApp y) :=
    Bicategory.isEquivalence_app MD.tensorUnit.rightUnitor y
  obtain ⟨γ₀⟩ := nonempty_cellAt_unit X X' s
  obtain ⟨c, hc⟩ := exists_cellsCommute (appEquivalence MD.tensorUnit.leftUnitor _) γ₀
  obtain ⟨ε, hε⟩ := exists_cellsPaste_left γ₀ c
  -- the law at objects `I ⊗ y`
  have h₁ {y : D} {p : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj MD.tensorUnit.unit y)}
      {r : CellAt X.braiding.app X'.braiding.app s
        (MD.tensorObj MD.tensorUnit.unit (MD.tensorObj MD.tensorUnit.unit y))}
      (hr : CellsPaste X.braiding.monoidality X'.braiding.monoidality ε p r) :
      CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp _) r p := by
    obtain ⟨δ, hδ⟩ := exists_cellsPaste_right γ₀ p
    obtain ⟨q, hq⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality c δ
    exact .of_comp (Bicategory.isEquivalence_app MD.associator ((_, _), _))
      (cellsCommute_assoc hε hδ hq hr)
      ((CellsCommute.tensor hc (cellsCommute_id δ) hq hδ).of_iso (MD.twoUnitors.lambda _ _))
  have h₂ {y : D} {γ : CellAt X.braiding.app X'.braiding.app s y}
      {δ : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj MD.tensorUnit.unit y)}
      (hδ : CellsPaste X.braiding.monoidality X'.braiding.monoidality ε γ δ) :
      CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp y) δ γ := by
    obtain ⟨p, hp⟩ := exists_cellsCommute (appEquivalence MD.tensorUnit.leftUnitor y) γ
    obtain ⟨t, ht⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality ε p
    exact .of_comp (SymBicatGeneral.isEquivalence_tensorHom _ (.id _) (hl y))
      (CellsCommute.tensor (cellsCommute_id ε) hp ht hδ)
      (((h₁ ht).comp hp).of_iso (MD.tensorUnit.lNat (MD.tensorUnit.lApp y)).symm)
  refine ⟨ε, h₂, fun {y γ δ} hδ => ?_⟩
  obtain ⟨v, hv⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality ε ε
  obtain ⟨t, ht⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality γ v
  obtain ⟨q, hq⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality δ ε
  obtain ⟨p, hp⟩ := exists_cellsCommute (appEquivalence MD.tensorUnit.rightUnitor y) γ
  obtain ⟨q', hq'⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality p ε
  have h₃ := ((cellsCommute_assoc hδ hv hq ht).comp
    (CellsCommute.tensor (cellsCommute_id γ) (h₂ hv) ht hδ)).of_iso (MD.twoUnitors.mu _ _).symm
  have h₄ := CellsCommute.tensor hp (cellsCommute_id ε) hq' hδ
  obtain rfl := h₃.source_unique (SymBicatGeneral.isEquivalence_tensorHom _ (hr y) (.id _)) h₄
  obtain rfl := hq.left_unique hq'
  exact hp

/-- The cell at the unit is determined by its pasting with itself. -/
theorem unitCellAt_unique {γ γ' : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit}
    {η η' : CellAt X.braiding.app X'.braiding.app s
      (MD.tensorObj MD.tensorUnit.unit MD.tensorUnit.unit)}
    (h : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ γ η)
    (hη : CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp _) η γ)
    (h' : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ' γ' η')
    (hη' : CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp _) η' γ') :
    γ = γ' := by
  obtain ⟨ε, hε, -⟩ := exists_unitCellAt X X' s
  have H {γ : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit}
      {η : CellAt X.braiding.app X'.braiding.app s
        (MD.tensorObj MD.tensorUnit.unit MD.tensorUnit.unit)}
      (h : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ γ η)
      (hη : CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorUnit.lApp _) η γ) :
      ε = γ := by
    obtain ⟨ζ, hζ⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality ε γ
    obtain rfl := (hε hζ).source_unique (Bicategory.isEquivalence_app MD.tensorUnit.leftUnitor _) hη
    exact hζ.left_unique h
  exact (H h hη).symm.trans (H h' hη')

end FurtherProofs.EmergentFermions
