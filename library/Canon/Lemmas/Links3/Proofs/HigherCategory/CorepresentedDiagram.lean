/-
The two forms of the Yoneda lemma for the mapping space out of a corepresented diagram.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.RezkLocalization
import Canon.Published3.SimplicialSet.SimplicialYoneda

/-!
# The mapping space out of a corepresented diagram

The mapping space out of the diagram of simplicial sets corepresented by an object `j` is the value
at `j`.  The isomorphism used by the proofs and the official one are the same, for the isomorphism
between the two forms of the mapping space.

## Main results

* `Published3.Links.CorepresentedDiagram.mapSpaceIso_trans_evalCorepresented`: the two isomorphisms
  agree.
-/

open CategoryTheory Opposite SimplicialPresheaf

namespace Published3.Links.CorepresentedDiagram

variable {J : Type} [SmallCategory J]

/-- **The simplicial Yoneda lemma.**  The isomorphism from the mapping space out of a corepresented
diagram to the value of the target is the official one. -/
theorem mapSpaceIso_trans_evalCorepresented (j : J) (Y : J ⥤ SSet.{0}) :
    RezkLocalization.mapSpaceIso (Canon.mapSpace.corep j) Y ≪≫ evalCorepresented j Y =
      Canon.mapSpace.evalCorep j Y := by
  refine Iso.ext ?_
  refine (comp_lift_app (RezkLocalization.mapSpaceIso (Canon.mapSpace.corep j) Y).hom).trans ?_
  have h : homEquiv (RezkLocalization.mapSpaceIso (Canon.mapSpace.corep j) Y).hom =
      Canon.mapSpace.homEquiv (𝟙 _) := Export.Higher.MapSpace.homEquiv.apply_symm_apply _
  rw [h]
  rfl

end Published3.Links.CorepresentedDiagram
