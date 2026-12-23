/-
The first column of a bisimplicial space.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedDecalage
import Canon.Lemmas.Links2.Proofs.SimplicialSet.Decalage

/-!
# The first column of a bisimplicial space

A proof about two-dimensional field theories maps the shifted levels of a bisimplicial space to its
first column. This is the official map from the décalage that keeps the new vertex alone.
-/

universe u

open CategoryTheory

namespace Published2.Links.Decalage

/-- The map of the proof to the first column of a bisimplicial space is the map from the décalage to
the constant simplicial object that keeps the new vertex, for every bisimplicial space. -/
theorem firstVertex_eq_vertex (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    FusionFieldTheory.PinnedDecalage.firstVertex Y =
      eqToHom (shifted_eq_dec Y) ≫ (Published2.Decalage.vertex _).app Y := by
  refine NatTrans.ext (funext fun n => ?_)
  rw [NatTrans.comp_app, eqToHom_app]
  exact (Category.id_comp (((Published2.Decalage.vertex _).app Y).app n)).symm

end Published2.Links.Decalage
