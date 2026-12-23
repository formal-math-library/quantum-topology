import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourReadings
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour

/-!
# The Hecke colours with one cluster and their diagonals

The non-empty finite sets of labels and their surjections give the Hecke colours with one cluster
and the diagonals between them.  The Ran space is the colimit of the powers of a curve along these
diagonals.

## Main definitions and results

* `FurtherNotions.LabelSet`: the category of the non-empty finite sets of labels.
* `FurtherNotions.LabelSet.toColour`: the Hecke colours with these labels.
* `FurtherNotions.LabelSet.colourMarks`, `FurtherNotions.LabelSet.keepsAllLabels`: the colours have one
  position and cluster, and the diagonals keep all labels.
-/

universe u

open CategoryTheory LanglandsStatement LanglandsTheory.RanTuples SatakeTheory

noncomputable section

namespace FurtherNotions

/-- The non-empty finite sets `{0, …, n}` of labels. -/
structure LabelSet : Type (u + 1) where
  /-- The last label. -/
  last : ℕ

namespace LabelSet

/-- The maps of sets of labels are the surjections. -/
instance : Category.{0} LabelSet.{u} where
  Hom I J := {φ : Fin (I.last + 1) → Fin (J.last + 1) // Function.Surjective φ}
  id _ := ⟨id, Function.surjective_id⟩
  comp φ ψ := ⟨ψ.1 ∘ φ.1, ψ.2.comp φ.2⟩

/-- **The Hecke colours with one cluster of labels**, with their diagonals. -/
def toColour : LabelSet.{u} ⥤ FactorisationOperad.{u + 1} where
  obj I := wholeObj I.last
  map φ := diagonal φ.1 φ.2
  map_id _ := factorisation_hom_ext rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ h => h.elim
  map_comp φ ψ := factorisation_hom_ext rfl (fun _ _ _ _ i =>
    (FactorisationOperad.compLabel_eq (diagonal φ.1 φ.2) (diagonal ψ.1 ψ.2) rfl rfl i).symm)
      fun _ _ _ _ _ _ h => h.elim

/-- The colours have one position and one cluster, without marked labels. -/
def colourMarks : ColourMarks toColour.{u} PEmpty.{u + 1} where
  hasOnePosition := ⟨fun _ => rfl, fun _ _ => rfl⟩
  isHecke _ _ := rfl
  cluster _ _ _ _ := trivial
  mark _ _ := PEmpty.elim
  label_mark _ _ _ _ i := i.elim

/-- The diagonals keep all labels. -/
theorem keepsAllLabels : KeepsAllLabels (ColourMarks.besideAlong toColour.{u}) :=
  ColourMarks.keepsLabels fun f _ _ _ => f.2

end LabelSet

end FurtherNotions

end
