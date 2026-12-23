/-
The degree of a map of the circle, read off a lift to the line.
-/
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Topology.CircleMapDegree

/-!
# The degree of a map of the circle and its lifts

## Main results

* `Published2.CircleDegree.mapDegree_eq_degree`: the degree defined on the fundamental group is the
  degree read off a lift to the real line.
-/

namespace Published2.CircleDegree

/-- The degree of a map of the circle, defined on the fundamental group, is the degree read off a
lift of the map to the real line. -/
theorem mapDegree_eq_degree (f : C(Circle, Circle)) : Circle.mapDegree f = Circle.degree f := by
  obtain ⟨ι, hι⟩ := Circle.exists_forall_mem_zpowers
  have h := Classical.epsilon_spec (p := fun n : ℤ =>
    ∀ ι : FundamentalGroup Circle 1, (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
      FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n)
    ⟨Circle.degree f, fun _ hι a => (Circle.mulEquivOfPath_map_eq_zpow_iff f hι a _).2 rfl⟩ ι hι
  exact (Circle.mulEquivOfPath_map_eq_zpow_iff f hι _ _).1
    (h (PathConnectedSpace.somePath (f 1) 1))

end Published2.CircleDegree
