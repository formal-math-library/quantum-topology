/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.LineBundles

/-!
# The space of flat connections of a surface

The flat connections of a surface each of whose components has an outgoing circle form a power of
the group.  For a simply connected compact group they are therefore a simply connected, locally
path-connected space without nontrivial line bundles.

## Main results

* `FurtherNotions.SurfaceComponents.simplyConnectedSpace_connection`
* `FurtherNotions.SurfaceComponents.locallyPathConnectedSpace_connection`
* `FurtherNotions.SurfaceComponents.hasTrivialLineBundles_connection`
-/

noncomputable section

namespace FurtherNotions.SurfaceComponents

open KTheory.ConjugationTwisting

variable {p q : ℕ} (S : SurfaceType p q) (G : Type) [TopologicalSpace G]

/-- The flat connections of a surface are the points of a power of the group. -/
def connectionHomeomorph : S.Connection G ≃ₜ
    ((Σ i, SurfaceSlot (S.genus i) (S.incoming i) (S.outgoing i) ⊕ Fin (S.outgoing i)) → G) where
  toFun x k := Sum.elim (x k.1).transport (x k.1).tailHolonomy k.2
  invFun f i := (fun s => f ⟨i, .inl s⟩, fun s => f ⟨i, .inr s⟩)
  left_inv _ := rfl
  right_inv f := funext fun ⟨i, s⟩ => by cases s <;> rfl
  continuous_toFun := continuous_pi fun ⟨i, s⟩ => by
    cases s with
    | inl s => exact (continuous_apply s).comp (continuous_fst.comp (continuous_apply i))
    | inr s => exact (continuous_apply s).comp (continuous_snd.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => (continuous_pi fun s => continuous_apply _).prodMk
    (continuous_pi fun s => continuous_apply _)

variable [SimplyConnectedSpace G]

/-- The flat connections of a surface form a simply connected space. -/
theorem simplyConnectedSpace_connection : SimplyConnectedSpace (S.Connection G) :=
  have := QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi (X := fun _ : Σ i,
    SurfaceSlot (S.genus i) (S.incoming i) (S.outgoing i) ⊕ Fin (S.outgoing i) => G)
  (connectionHomeomorph S G).toHomotopyEquiv.simplyConnectedSpace

variable [LocallyPathConnectedSpace G]

/-- The flat connections of a surface form a locally path-connected space. -/
theorem locallyPathConnectedSpace_connection : LocallyPathConnectedSpace (S.Connection G) :=
  (connectionHomeomorph S G).isOpenEmbedding.locallyPathConnectedSpace

/-- The flat connections of a surface form a space without nontrivial line bundles. -/
theorem hasTrivialLineBundles_connection [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] :
    AngleCocycle.HasTrivialLineBundles (S.Connection G) :=
  FurtherProofs.PushForward.hasTrivialLineBundles_of_retract
    FurtherProofs.PushForward.hasTrivialLineBundles_pi
    (connectionHomeomorph S G).symm.continuous (connectionHomeomorph S G).continuous
    (connectionHomeomorph S G).symm_apply_apply

end FurtherNotions.SurfaceComponents
