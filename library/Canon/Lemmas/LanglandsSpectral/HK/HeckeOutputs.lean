import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# The three kinds of outputs of operations of Hecke actions

An operation of Hecke actions has the module, a colour of the factorisation part or a scalar as
output.  A part of one with a colour as output has such an output, and so for scalars.

## Main results

* `LanglandsSpectral.exists_kept_operation`: the three kinds.
* `LanglandsSpectral.isEmpty_colour_to_module` and its analogues: the maps that do not exist.
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace LanglandsSpectral

/-- Every operation has one of the three kinds of outputs. -/
theorem exists_kept_operation (ρ : Operation HeckeActionOperad.toFinPtd.{w}) :
    (∃ σ : ModuleOperation.{w}, σ.toOperationObj = ρ) ∨
      (∃ τ : ColourOperation.{w}, τ.whole = ρ) ∨
        ∃ s : ScalarOperation.{w}, s.whole = ρ := by
  obtain ⟨a, b, f, r⟩ := ρ
  change Fin b.positions at r
  induction r using Fin.addCases with
  | left c => exact Or.inr (Or.inl ⟨⟨a, b, f, c⟩, rfl⟩)
  | right i =>
    induction i using Fin.lastCases with
    | last => exact Or.inl ⟨⟨a, b, f⟩, rfl⟩
    | cast j => exact Or.inr (Or.inr ⟨⟨a, b, f, j⟩, rfl⟩)

/-- A colour has no part with the module as output. -/
theorem isEmpty_colour_to_module (τ : ColourOperation.{w}) (σ : ModuleOperation.{w}) :
    IsEmpty (τ.whole ⟶ σ.toOperationObj) := ⟨fun f => by
  obtain ⟨a, ha, -⟩ := (positionsMap_eq_castAdd f.post _ τ.root).1 f.map_root
  have := congrArg Fin.val ha
  change a.val = σ.tgt.points.index.card + σ.tgt.scalars.card at this
  have : a.val < σ.tgt.points.index.card := a.isLt
  omega⟩

/-- A scalar has no part with the module as output. -/
theorem isEmpty_scalar_to_module (s : ScalarOperation.{w}) (σ : ModuleOperation.{w}) :
    IsEmpty (s.whole ⟶ σ.toOperationObj) := ⟨fun f => by
  obtain ⟨a, ha, -⟩ := (scalarEmbedding.map_eq_some f.post _ s.root).1 f.map_root
  have := congrArg Fin.val ha
  change σ.tgt.points.index.card + a.val = σ.tgt.points.index.card + σ.tgt.scalars.card at this
  have : a.val < σ.tgt.scalars.card := a.isLt
  omega⟩

/-- A colour has no part with a scalar as output. -/
theorem isEmpty_colour_to_scalar (τ : ColourOperation.{w}) (s : ScalarOperation.{w}) :
    IsEmpty (τ.whole ⟶ s.whole) := ⟨fun f => by
  obtain ⟨a, ha, -⟩ := (positionsMap_eq_castAdd f.post _ τ.root).1 f.map_root
  have := congrArg Fin.val ha
  simp [scalarEmbedding] at this
  omega⟩

/-- A scalar has no part with a colour as output. -/
theorem isEmpty_scalar_to_colour (s : ScalarOperation.{w}) (τ : ColourOperation.{w}) :
    IsEmpty (s.whole ⟶ τ.whole) := ⟨fun f => by
  obtain ⟨a, ha, -⟩ := (scalarEmbedding.map_eq_some f.post _ s.root).1 f.map_root
  have := congrArg Fin.val ha
  have : τ.root.val < τ.tgt.points.index.card := τ.root.isLt
  simp [scalarEmbedding, algebraEmbedding, KeptOperation.whole] at *
  omega⟩

end LanglandsSpectral
