/-
Fermions of the unit commute with the cells over them.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# The cells over a fermion

Let `s` be an endomorphism of the unit whose interchange with itself is the negative of the
identity. Its double interchange with itself is the identity, so `s` commutes with the cells over it
at the unit.

* `FurtherProofs.EmergentFermions.cellsCommute_of_endSwap`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- **A fermion of the unit commutes with the cells over it.** -/
theorem cellsCommute_of_endSwap {D : Type u} [Bicategory.{w, v} D]
    [∀ a b : D, Preadditive (a ⟶ b)] {MD : MonoidalBicategory D}
    {u : TwoHalfBraiding MD MD.tensorUnit.unit} {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
    (ε : CellAt u.app u.app s MD.tensorUnit.unit) : CellsCommute u.squares u.squares s ε ε := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  have h₁ : (MD.tensorUnit.endSwap θ s s).hom ≫ (MD.tensorUnit.endSwap θ s s).hom =
      𝟙 (s ≫ s) := by
    simp [hs]
  exact ((commutesWith_unit_iff (N := (· = s)) θ u s).2 fun _ hq => hq ▸ h₁).natural
    (nonempty_app_lApp_iso u) ε s rfl

end FurtherProofs.EmergentFermions
