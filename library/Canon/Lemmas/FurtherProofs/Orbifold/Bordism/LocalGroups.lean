/-
Local groups of closed three-orbifolds which consist of slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Local groups of closed three-orbifolds

## Main results

* `FurtherProofs.Orbifold.IsDivision.hasOrder`,
  `FurtherProofs.Orbifold.IsDivision.hasIndexStep`
-/

open scoped Manifold

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι : Type}

/-- **The orders of the local groups** of a closed three-orbifold are those of its slices. -/
theorem IsDivision.hasOrder {N : ι → 𝒮} {y m} (h : IsDivision N F y m) {q : ℕ}
    (hN : ∀ i, HasOrder q (𝓡 3) (datum (N i)).Slice) : HasOrder q (𝓡 3) Y := fun z => by
  obtain ⟨⟨j, x⟩, hx⟩ := h.bijective.2 (OrbifoldSpace.proj z)
  obtain ⟨e, he, hey, hep, -⟩ := h.isCoveredAt j x
  exact hep.hasOrderAt (hN j)
    ((congrArg (· ∈ e.target) (hey.self_of_nhds.trans hx)).mp (e.map_source he))

/-- **Closed three-orbifolds which consist of slices** have local groups of order at most two. -/
theorem IsDivision.hasIndexStep {N : ι → FloerSlice} {y m} (h : IsDivision N F y m) :
    HasIndexStep 4 (𝓡 3) Y :=
  IsLocallyDouble.hasIndexStep <| hasOrder_two_iff.1 <| h.hasOrder fun i =>
    hasOrder_two_iff.2 (N i).isLocallyDouble

end FurtherProofs.Orbifold
