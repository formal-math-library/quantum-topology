/-
The identity 2-morphism of a central algebra, as a cell of a subtheory of braided tensor categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsEnd

/-!
# The identity 2-morphism of a central algebra

Let `S` be a subtheory of the Morita theory of braided tensor categories and `C` a central algebra
of `S`. The proofs on dualizability use the bicategory `Cells C C` of the centered bimodule
categories of `S` over `C`, with the distinguished object
`BraidedDualizability.ThreeCells.Cells.regular C`. It is the official identity 2-morphism
`PrTensor.CenteredBimod.regular` of `C`, the central algebra `C` as a centered bimodule over itself,
for every subtheory and every central algebra.

## Main statements

* `Published2.Links.RegularCell.eq_regular_iff`: the cell `Cells.regular C` is the only one with
  the identity 2-morphism of `C` as its centered bimodule category.
-/

open PrTensor BraidedDualizability.ThreeCells

namespace Published2.Links.RegularCell

universe u

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj}

/-- **The identity 2-morphism.** A cell over a central algebra `C` is the cell `Cells.regular C` of
the proofs exactly when its centered bimodule category is the official identity 2-morphism
`CenteredBimod.regular` of `C`. -/
theorem eq_regular_iff (C : S.One X Y) (M : Cells C C) :
    M = Cells.regular C ↔ M.val.1 = CenteredBimod.regular C.1 := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨M⟩ := M
  exact congrArg _ (Subtype.ext h)

end Published2.Links.RegularCell
