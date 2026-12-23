import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.CuspFlag
import Canon.Published3.HigherTeichmuller.CuspFlag

/-!
# The flag at a cusp of a simply connected cover

The flag of a framed local system at a cusp of the cover is carried to a base point along the image
of a path.  The proofs take one path between two points of a simply connected cover, and the
official notion takes all.
-/

namespace Published3.Links.CuspFlag

open FockGoncharov GarsideBaxter.DonaldsonThomas

/-- **The flags at the cusps** of a simply connected cover agree. -/
theorem isCuspFlag_iff {K : Type*} [Field K] {m : ℕ} {M : Type*} [TopologicalSpace M]
    {P : Finset M} {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {p : X → ↥((P : Set M)ᶜ)} (L : FramedLocalSystem K m P) (hp : Continuous p) (l : Filter X)
    (e : X) (G : Flag K m) :
    GarsideBaxter.DonaldsonThomas.IsCuspFlag L hp l e G ↔
      Published3.IsCuspFlag L ⟨p, hp⟩ e l G := by
  refine exists_congr fun q => and_congr Iff.rfl (Filter.eventually_congr (.of_forall fun z => ?_))
  exact ⟨fun h γ => (congrArg (· • _) (transport_map_eq (hp := hp) γ)).trans h.symm,
    fun h => (h (PathConnectedSpace.somePath z e)).symm⟩

end Published3.Links.CuspFlag
