import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Links2.Proofs.Bordism.BoundaryInclusion
import Canon.Other.Proofs.Lemmas.TQFT.Surface.EndComponents
import Canon.Published2.PositiveBoundary

/-!
# Bordisms each component of which has incoming, or outgoing, boundary

The proofs ask that every non-empty open and closed part of a bordism meets the incoming boundary.
The components of a compact manifold are open and closed, so this says that every component has
incoming boundary, as in the official notion.

## Main results

* `Published2.Links.Bordism.hasIncomingBoundary_official_iff`: the incoming boundary.
* `Published2.Links.Bordism.hasPositiveBoundary_official_iff`: the outgoing boundary.
-/

open Set

namespace Published2.Links.Bordism

open PositiveBoundary

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- Let `b` be a map to a space with open components, and `a` the same map to a homeomorphic space.
Every component contains a value of `b` exactly when every non-empty open and closed set contains a
value of `a`. -/
theorem forall_connectedComponent_iff {S T A : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [LocallyConnectedSpace T] (e : S ≃ₜ T) {a : A → S} {b : A → T} (h : ∀ y, b y = e (a y)) :
    (∀ x : T, ∃ y, b y ∈ connectedComponent x) ↔
      ∀ K : Set S, IsClopen K → K.Nonempty → ∃ y, a y ∈ K := by
  simp only [h]
  constructor
  · rintro h K hK ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h (e x)
    have := (hK.preimage e.symm.continuous).connectedComponent_subset
      (show e x ∈ e.symm ⁻¹' K by simpa using hx) hy
    exact ⟨y, by simpa using this⟩
  · intro h x
    exact h (e ⁻¹' connectedComponent x) (isClopen_connectedComponent.preimage e.continuous)
      ⟨e.symm x, by simpa using mem_connectedComponent⟩

/-- Every component of the official bordism has incoming boundary exactly when every non-empty open
and closed part of the bordism of the proofs meets the incoming boundary. -/
theorem hasIncomingBoundary_official_iff (W : Canon.Bordism X Y) :
    HasIncomingBoundary (official W) ↔ W.PartsMeetIn :=
  have := BordismB.locallyConnectedSpace (official W)
  forall_connectedComponent_iff (officialDiffeomorph W).toHomeomorph fun x =>
    boundaryInclusion_official W (.inl x)

/-- Every component of the official bordism has outgoing boundary exactly when every non-empty open
and closed part of the bordism of the proofs meets the outgoing boundary. -/
theorem hasPositiveBoundary_official_iff (W : Canon.Bordism X Y) :
    HasPositiveBoundary (official W) ↔ W.PartsMeetOut :=
  have := BordismB.locallyConnectedSpace (official W)
  forall_connectedComponent_iff (officialDiffeomorph W).toHomeomorph fun y =>
    boundaryInclusion_official W (.inr y)

end Published2.Links.Bordism
