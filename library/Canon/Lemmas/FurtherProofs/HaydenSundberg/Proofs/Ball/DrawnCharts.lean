/-
Khovanov maps of cobordisms read in the charts of diagrams.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Charts
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion

/-!
# Maps in the charts of diagrams

A chart of a link is a track to a drawn link.  In the charts of chosen diagrams a cobordism has the
map of any movie presenting it, up to a sign; in the charts of drawn links by products it has its
own map.

## Main results

* `FurtherProofs.HaydenSundberg.exists_sign_value_of_isPresentedBy`.
* `FurtherProofs.HaydenSundberg.value_cylinder`.
-/

open BarNatan CategoryTheory Lasagna Lasagna.GlTwo
open scoped Manifold

noncomputable section

-- the instance that the statements find, ahead of one that the lemmas import
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace FurtherProofs.HaydenSundberg

variable (so : StateOrders) {L M : SpaceLink}

/-- In the charts of chosen diagrams a cobordism has the map of a movie presenting it, up to a
sign. -/
theorem exists_sign_value_of_isPresentedBy {D : ClarkMorrisonWalker.DiagramChoice L.2}
    {D' : ClarkMorrisonWalker.DiagramChoice M.2} {S : Knot.LinkCobordism L.2 M.2}
    {m : Movie D.diagram D'.diagram} (hm : ClarkMorrisonWalker.IsPresentedBy D D' S m) :
    ∃ ε : ℤˣ, ∀ r, Chart.value so (L := L) (M := M)
      ⟨⟨D.diagram, D.frame, D.showsFrame⟩, D.track, D.track_isTrack⟩
      ⟨⟨D'.diagram, D'.frame, D'.showsFrame⟩, D'.track, D'.track_isTrack⟩ S r =
        (ε : ℤ) • (m.homologyMap khFunctor so r).hom := by
  obtain ⟨J, S', -, hrep, hiso⟩ := hm
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_value (X := ⟨D.diagram, D.frame, D.showsFrame⟩)
    (Y := ⟨D'.diagram, D'.frame, D'.showsFrame⟩) so hrep (Knot.LinkCobordism.IsotopicB.refl S')
  refine ⟨ε, fun r => (congrFun (DrawnRecord.value_eq_of_toHom so ?_) r).trans (hε r)⟩
  have e := Knot.LinkCobordism.toHom_toCollared_eq hiso
  simp only [Knot.LinkCobordism.toHom_toCollared_stack] at e
  rw [Chart.toHom_carried]
  change D.track.reverse.toCollared.toHom ≫ _ ≫ D'.track.toCollared.toHom = _
  rw [← e, ← Category.assoc, D.track_isTrack.toHom_reverse_comp, Category.id_comp]

/-- In the charts of drawn links by products a cobordism has its own map. -/
theorem value_cylinder {X Y : DrawnRecord} (S : Knot.LinkCobordism X.link Y.link) (r : ℤ) :
    Chart.value so (L := ⟨_, X.link⟩) (M := ⟨_, Y.link⟩)
      ⟨X, Knot.LinkCobordism.cylinder X.link, isTrack_cylinder ⟨_, X.link⟩⟩
      ⟨Y, Knot.LinkCobordism.cylinder Y.link, isTrack_cylinder ⟨_, Y.link⟩⟩ S r =
        DrawnRecord.value so X Y S r := by
  refine congrFun (DrawnRecord.value_eq_of_toHom so ?_) r
  rw [Chart.toHom_carried]
  have h := (isTrack_cylinder ⟨_, X.link⟩).toHom_reverse_comp
  change (Knot.LinkCobordism.cylinder X.link).reverse.toCollared.toHom ≫
    (Knot.LinkCobordism.cylinder X.link).toCollared.toHom = _ at h
  change (Knot.LinkCobordism.cylinder X.link).reverse.toCollared.toHom ≫ S.toCollared.toHom ≫
    (Knot.LinkCobordism.cylinder Y.link).toCollared.toHom = _
  rw [Knot.LinkCobordism.toHom_cylinder, Category.comp_id] at h
  rw [Knot.LinkCobordism.toHom_cylinder]
  erw [h, Category.id_comp, Category.comp_id]

end FurtherProofs.HaydenSundberg

end
