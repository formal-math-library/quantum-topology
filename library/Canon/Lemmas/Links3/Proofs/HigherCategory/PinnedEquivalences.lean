/-
The invertible arrows of the complete Segal space of a quasicategory.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.Completion
import Canon.Lemmas.Links3.Proofs.HigherCategory.ClassificationDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Completeness

/-!
# The invertible arrows of the classification diagram

The classification diagram of a quasicategory with its equivalences is a complete Segal space.  The
proofs single out the simplices of its space of arrows whose vertices are equivalences of the
quasicategory.  This is the official space of invertible arrows.

## Main result

* `Published3.Links.PinnedEquivalences.pinnedEquivalences_eq`: the two subspaces are equal.
-/

universe u

open CategoryTheory

namespace Published3.Links.PinnedEquivalences

/-- **Invertible arrows**: the pinned equivalences of a quasicategory are the official invertible
arrows of its official classification diagram. -/
theorem pinnedEquivalences_eq (S : SSet.{u}) [SSet.Quasicategory S] :
    Canon.pinnedEquivalences S = HigherCat.invSpace (classificationDiagram S.core) := by
  have hS : S.HasEquivalenceHornFillers := SSet.hasEquivalenceHornFillers
  have h := Canon.isCompleteSegalSpace_pinnedDiagram_core hS
  have h1 : ∀ {X Y : SimplicialObject SSet.{u}}, X = Y → HEq (HigherCat.invSpace X)
      (HigherCat.invSpace Y) := by
    rintro X _ rfl
    rfl
  rw [← Canon.invertibleEdges_pinnedDiagram_core hS,
    Completion.invertibleEdges_eq_invSpace fun m => h.isKan _]
  exact eq_of_heq (h1 (ClassificationDiagram.pinnedDiagram_eq _))

end Published3.Links.PinnedEquivalences
