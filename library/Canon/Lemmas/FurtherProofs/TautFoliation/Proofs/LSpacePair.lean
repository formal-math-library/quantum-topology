/-
An L-space with a taut foliation gives one of the lowest universe with a contact pair.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.LSpaceInvariance
import Canon.Lemmas.FurtherProofs.TautFoliation.Proofs.ContactPairExists
import Canon.Lemmas.FurtherProofs.TautFoliation.SmallContactPair

/-!
# L-spaces with taut foliations and with contact pairs

To show that an L-space has no co-orientable taut foliation it is enough to show that an L-space of
the lowest universe has no contact pair.

## Main result

* `FurtherProofs.TautFoliation.exists_isContactPair_of_isLSpace`
-/

open Manifold Topology.Pseudogroup HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- **An L-space with a co-orientable taut foliation is homeomorphic to one with a contact pair**,
of the lowest universe. -/
theorem exists_isContactPair_of_isLSpace {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {F : CodimensionFoliation 3 1 Y} (hco : IsCoorientable F) (ht : IsTaut (𝓡 3) F)
    (hL : IsLSpace Y) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N)
      (β α α' : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsContactPair o β α α' ∧
        IsLSpace N := by
  obtain ⟨M, _, _, _, e, o, β, α, α', h⟩ := exists_isContactPair hor hY hco ht
  have := hY.2.2.1
  have := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := e.compactSpace
  obtain ⟨N, _, _, _, e', oN, β', α₁, α₂, h'⟩ := h.exists_type_zero
  set E := e.trans e'.symm
  have := E.t2Space
  exact ⟨N, _, this, E.compactSpace, E.surjective.connectedSpace E.continuous, _, ‹_›, oN, β',
    α₁, α₂, h', GraphManifold.isLSpace_of_homeomorph E hL⟩

end FurtherProofs.TautFoliation
