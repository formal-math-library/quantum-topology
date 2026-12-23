import Canon.Knot.Basic

/-!
# The image of a knot

## Main results

* `FurtherProofs.DInvariant.Knot.Link.carrier_eq_range`: the image of a knot is the image of its
  component. -/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image of a knot is the image of its one component. -/
theorem carrier_eq_range (L : Link I M 1) : L.carrier = Set.range (L 0) := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩

end Link

end FurtherProofs.DInvariant.Knot
