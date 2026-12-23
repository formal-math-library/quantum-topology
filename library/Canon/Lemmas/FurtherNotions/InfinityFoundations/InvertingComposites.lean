import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.FunctorOfVertex
import Canon.Lemmas.InfinityCat.LocalObjects.LocalRestriction

/-!
# Composites with a localisation functor invert the localised edges

Let `L` be a left adjoint of the inclusion of the `S`-local objects.  A functor `f` out of the
local objects that preserves small colimits gives a functor `L ≫ f` that preserves small colimits
and carries the edges in `S` to invertible edges.  This is the elementary half of the universal
property `InfinityCat.exists_isEquivalence_uliftRestriction_localSubcategory`.

See more: Lurie, *Higher topos theory*, Proposition 5.5.4.20.

## Main results

* `mem_cocontinuousInvertingFunctors_iff`: the vertices of this full subcategory of functors.
* `comp_mem_cocontinuousInvertingFunctors`: composites with the localisation functor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherNotions.InvertingComposites

variable {C D : SSet.{u}} (S : Set (C _⦋1⦌))

/-- A functor is among those that preserve small colimits and invert `S` when it does both. -/
theorem mem_cocontinuousInvertingFunctors_iff (F : C ⟶ D) :
    homVertexEquiv C D F ∈ (cocontinuousInvertingFunctors.{w} S D).obj _ ↔
      PreservesSmallColimits.{w} F ∧
        ∀ s ∈ S, InfinityCat.IsInvertibleEdge (Edge.mk' (F.app _ s)) := by
  refine and_congr ((mem_cocontinuousFunctors_iff _).trans (by rw [Equiv.symm_apply_apply]))
    ((vertex_mem_fullSubcomplex_iff _).trans ?_)
  change (∀ s ∈ S, InvertsEdge _ s) ↔ _
  rw [lift_comp_uncurry_homVertexEquiv]
  rfl

variable {S}

/-- **Composites with the localisation functor invert the localised edges.** -/
theorem comp_mem_cocontinuousInvertingFunctors [Quasicategory C]
    {L : C ⟶ (localSubcategory S : SSet.{u})} (hL : IsLeftAdjoint L (localSubcategory S).ι)
    {f : (localSubcategory S : SSet.{u}) ⟶ D} (hf : PreservesSmallColimits.{w} f) :
    homVertexEquiv C D (L ≫ f) ∈ (cocontinuousInvertingFunctors.{w} S D).obj _ := by
  refine (mem_cocontinuousInvertingFunctors_iff S _).2
    ⟨PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_reflector hL) hf,
      fun s hs ↦ ?_⟩
  obtain ⟨I⟩ := hL.isInvertibleEdge_app_of_mem hs
  let J : (Edge.mk' ((L ≫ f).app _ s)).InvStruct := (I.map f).ofEq rfl
  exact ⟨_, _, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

end FurtherNotions.InvertingComposites
