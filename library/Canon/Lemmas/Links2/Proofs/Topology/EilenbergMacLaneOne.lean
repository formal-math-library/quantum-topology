/-
Eilenberg–MacLane spaces of type `(π, 1)` in the proofs and officially.
-/
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Other.Proofs.Manifold.Aspherical
import Canon.Topology.EilenbergMacLane

/-!
# Eilenberg–MacLane spaces of type `(π, 1)`

In the proofs a space of type `(π, 1)` is a path-connected space with fundamental group `π` and
trivial higher homotopy groups.  This is the official `IsEilenbergMacLaneOneB`, for every space.
The official `IsEilenbergMacLaneOne` asks for a contractible covering space instead of trivial
higher homotopy groups.  It agrees with the notion of the proofs exactly on the spaces that have a
contractible covering space.

## Main results

* `Published2.Links.EilenbergMacLaneOne.iff_isEilenbergMacLaneOneB`: the notion of the proofs is the
  official one by homotopy groups, for every space.
* `Published2.Links.EilenbergMacLaneOne.isEilenbergMacLaneOne_iff`: the official notion by coverings
  is the notion of the proofs for the spaces with a contractible covering space.
-/

universe u

namespace Published2.Links.EilenbergMacLaneOne

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X]

/-- **Spaces of type `(π, 1)` agree.** A space is of type `(π, 1)` in the proofs exactly if it is an
Eilenberg–MacLane space of type `K(π, 1)` in the official sense, for every space and every group. -/
theorem iff_isEilenbergMacLaneOneB :
    Canon.IsEilenbergMacLaneSpaceOne G X ↔ IsEilenbergMacLaneOneB G X :=
  ⟨fun h => ⟨h.pathConnectedSpace, fun x => ⟨h.nonempty_mulEquiv x,
      fun n hn => h.subsingleton_homotopyGroup n hn x⟩⟩,
    fun h => ⟨h.1, fun x => (h.2 x).1, fun n hn x => (h.2 x).2 n hn⟩⟩

/-- A space with a contractible covering space has trivial homotopy groups in all dimensions at
least two, if it is path connected. -/
theorem subsingleton_homotopyGroup [PathConnectedSpace X] {E : Type*} [TopologicalSpace E]
    [ContractibleSpace E] {p : E → X} (hp : IsCoveringMap p) {n : ℕ} (hn : 2 ≤ n) (x : X) :
    Subsingleton (HomotopyGroup (Fin n) X x) := by
  obtain ⟨e, rfl⟩ := hp.surjective_of_pathConnectedSpace x
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact hp.subsingleton_homotopyGroup_base e (HomotopyGroup.subsingleton_of_contractibleSpace e)

/-- A space is a `K(π, 1)` in the official sense by coverings exactly if it is a space of type
`(π, 1)` in the proofs and has a contractible covering space. -/
theorem isEilenbergMacLaneOne_iff :
    IsEilenbergMacLaneOne G X ↔ Canon.IsEilenbergMacLaneSpaceOne G X ∧
      ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧ ContractibleSpace E := by
  refine ⟨fun h => ⟨⟨h.pathConnectedSpace, h.nonempty_mulEquiv, fun n hn x => ?_⟩,
    h.exists_contractible_cover⟩, fun h => ⟨h.1.pathConnectedSpace, h.1.nonempty_mulEquiv, h.2⟩⟩
  have := h.pathConnectedSpace
  obtain ⟨E, _, p, hp, _⟩ := h.exists_contractible_cover
  exact subsingleton_homotopyGroup hp hn x

end Published2.Links.EilenbergMacLaneOne
