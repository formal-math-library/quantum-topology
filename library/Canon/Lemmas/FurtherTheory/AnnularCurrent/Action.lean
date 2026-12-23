/-
The map that the chain operators of sl₂(∧) induce on homology is the annular action.
-/
import Canon.Khovanov.AnnularAction
import Canon.Lemmas.Khovanov.AnnularAction

/-!
# The induced map is the action

An annular action is determined by its values at the classes of cycles, so the map induced by the
chain operators is the one whose existence is known.
-/

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

/-- The map that the chain operators induce on homology meets the conditions of an annular
action. -/
theorem isAnnularAction_annularAction (A : AnnularPD) (o : A.toPD.Orientation) :
    IsAnnularAction A o (annularAction A) := by
  obtain ⟨ρ, hρ⟩ := exists_isAnnularAction (isAnnularWeight_arcSign A) o
  have h : ρ = annularAction A := LinearMap.ext fun x => LinearMap.ext fun v => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨_, e⟩ := hρ.2 x z
    exact e
  exact h ▸ hρ

end FurtherTheory.AnnularCurrent
