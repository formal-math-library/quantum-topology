import Canon.Bridge.Proofs.LinkHomology.Realization

/-!
# Disjoint box maps

The proofs about the Khovanov homotopy type use their own wedges of spheres, their own spaces of
little boxes and their own maps of wedges, `Canon.LinkHomology.SphereWedge.boxMap`.  Up to the
homeomorphisms between the spaces these are the official disjoint box maps `BoxMap.induced`.

## Main definition

* `Published2.Links.Boxes.configHomeomorph`: the spaces of little boxes.

## Main results

* `Published2.Links.Boxes.boxMap_eq`, `Published2.Links.Boxes.induced_eq`: the maps that a
  collection of little boxes induces.
-/

namespace Published2.Links.Boxes

open Canon.LinkHomology Burnside
open _root_.BoxMap (Config induced)
open _root_.BoxMap.Wedge (sphereWedgeHomeomorph)

variable {k : ℕ} {A X Y : Type} {s : A → X}

/-- The spaces of little boxes of the proofs and the official ones are homeomorphic: a collection
of boxes goes to the collection with the same corners. -/
def configHomeomorph : Config k s ≃ₜ BoxSpace k s where
  toFun := boxSpaceOfConfig
  invFun e :=
    ⟨fun a => (e.box a).lower, fun a => (e.box a).upper, fun a => (e.box a).lower_lt_upper,
      fun a p hp => by
        have h := e.subset_unit a (show p ∈ (e.box a).toSet from fun i => ⟨hp.1 i, hp.2 i⟩)
        exact ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun a b hab hs => Set.disjoint_left.2 fun p hp hq =>
        Set.disjoint_left.1 (e.disjoint a b hab hs)
          (show p ∈ (e.box a).toSet from fun i => ⟨hp.1 i, hp.2 i⟩)
          fun i => ⟨hq.1 i, hq.2 i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_boxSpaceOfConfig
  continuous_invFun := continuous_induced_rng.2 <| .prodMk
    (continuous_pi fun a => Box.continuous_lower.comp (BoxSpace.continuous_box a))
    (continuous_pi fun a => Box.continuous_upper.comp (BoxSpace.continuous_box a))

variable [Finite A] (t : A → Y)

/-- The map of wedges that a collection of little boxes induces in the proofs is the official
disjoint box map. -/
theorem boxMap_eq (e : BoxSpace k s) : SphereWedge.boxMap t e =
    sphereWedgeHomeomorph.symm ∘ induced s t (configHomeomorph.symm e) ∘ sphereWedgeHomeomorph :=
  funext fun z => sphereWedgeHomeomorph.eq_symm_apply.2
    (ofSphereWedge_boxMap t (configHomeomorph.symm e) z)

/-- The official disjoint box map is the map of the proofs. -/
theorem induced_eq (e : Config k s) : ⇑(induced s t e) =
    sphereWedgeHomeomorph ∘ SphereWedge.boxMap t (configHomeomorph e) ∘
      sphereWedgeHomeomorph.symm :=
  funext fun z => (congrArg (induced s t e) (sphereWedgeHomeomorph.apply_symm_apply z)).symm.trans
    (ofSphereWedge_boxMap t e (sphereWedgeHomeomorph.symm z)).symm

end Published2.Links.Boxes
