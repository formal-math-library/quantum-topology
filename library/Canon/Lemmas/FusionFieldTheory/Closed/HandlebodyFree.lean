/-
The fundamental group of a bordism which realises a handlebody is free.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyLoops
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel

/-!
# The loops of a handlebody

A bordism which realises an embedded handlebody of genus `g` is homeomorphic to the standard one,
whose fundamental group is free on the loops around its `g` holes.  So at every point of such a
bordism `g` loops carry the homomorphisms to any group to the tuples of their values.

## Main results

* `FusionFieldTheory.nonempty_homeomorph_handlebody`: the bordism is the standard handlebody.
* `FusionFieldTheory.exists_loops_of_isSmoothHandlebody`: the loops.
-/

open scoped Manifold ContDiff
open Set Function BordismB Manifold3

noncomputable section

namespace FusionFieldTheory

/-- A bordism which realises an embedded handlebody is homeomorphic to the standard one. -/
theorem nonempty_homeomorph_handlebody {M : ClosedOrientedManifold 3} {g : ℕ}
    {K : Set M.carrier} (hK : IsSmoothHandlebody g K)
    {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hW : IsOutgoingRegion o K W j) : Nonempty (W.carrier ≃ₜ handlebody g) := by
  obtain ⟨e₀, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  obtain ⟨-, e, -⟩ := exists_homeomorph_of_isSmoothHandlebody hK hW
  exact ⟨e.symm.trans e₀⟩

/-- **The loops.** At every point of a bordism which realises an embedded handlebody of genus `g`
there are `g` loops on which the homomorphisms to any group take all tuples of values, each
once. -/
theorem exists_loops_of_isSmoothHandlebody {M : ClosedOrientedManifold 3} {g : ℕ}
    {K : Set M.carrier} (hK : IsSmoothHandlebody g K)
    {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hW : IsOutgoingRegion o K W j) (w : W.carrier) :
    ∃ γ : Fin g → FundamentalGroup W.carrier w, ∀ (G : Type) [Group G],
      Bijective fun (β : FundamentalGroup W.carrier w →* G) i => β (γ i) := by
  obtain ⟨e⟩ := nonempty_homeomorph_handlebody hK hW
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  have : PathConnectedSpace (smoothHandlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_smoothHandlebody g)
  obtain ⟨e₀, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : PathConnectedSpace (handlebody g) := e₀.surjective.pathConnectedSpace e₀.continuous
  let Φ : FreeGroup (Fin g) ≃* FundamentalGroup W.carrier w :=
    (ψ.symm.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ (e w))).trans
      (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv w).symm
  refine ⟨fun i => Φ (FreeGroup.of i), fun G _ => ?_⟩
  exact ((Φ.monoidHomCongrLeftEquiv (N := G)).symm.trans FreeGroup.lift.symm).bijective

end FusionFieldTheory
