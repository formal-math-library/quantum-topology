/-
The winding of a circle valued map of the plane on a circle and the degree of a map of the circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Lemmas.Topology.CircleMapExtension
import Canon.Topology.CircleMapDegree

/-!
# The winding of a circle valued map on a circle of the plane

`Circle.winding g p r` is defined for circle valued maps `g` of the whole plane, and counts the
turns of `g` on the circle of centre `p` and radius `r`.  The official `Circle.mapDegree` is the
degree of a continuous map of the unit circle to itself.

## Main results

* `Published2.Links.Plane.winding_eq_mapDegree`: the winding is the degree on that circle.
* `Published2.Links.Plane.mapDegree_eq_winding`: every degree is a winding.
-/

open Jordan (dir)

namespace Published2.Links.Plane

/-- The official degree of a continuous map of the unit circle is the one read off a lift of the map
to the line. -/
theorem mapDegree_eq_degree (f : C(Circle, Circle)) : Circle.mapDegree f = Circle.degree f := by
  obtain ⟨ι, hι⟩ := Circle.exists_forall_mem_zpowers
  exact (Circle.mulEquivOfPath_map_eq_zpow_iff f hι (PathConnectedSpace.somePath (f 1) 1) _).1
    (Classical.epsilon_spec (p := fun n : ℤ => ∀ ι : FundamentalGroup Circle 1,
      (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
        FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n)
      ⟨_, fun _ hι a => (Circle.mulEquivOfPath_map_eq_zpow_iff f hι a _).2 rfl⟩ ι hι _)

/-- For a map `g` of the plane to the circle that is continuous on the circle of centre `p` and
radius `r`, the winding of `g` there is the official degree of the map `u ↦ g (p + r u)` of the unit
circle. -/
theorem winding_eq_mapDegree {g : ℂ → Circle} {p : ℂ} {r : ℝ}
    (h : Continuous fun u : Circle => g (p + r * u)) :
    Circle.winding g p r = Circle.mapDegree ⟨_, h⟩ := by
  rw [Circle.winding, dif_pos h, mapDegree_eq_degree]

/-- The official degree of a continuous map of the unit circle to itself is the winding on the unit
circle of its extension to the plane that is constant on rays from zero. -/
theorem mapDegree_eq_winding (f : C(Circle, Circle)) :
    Circle.mapDegree f = Circle.winding (fun z => f (dir z)) 0 1 := by
  have h : ∀ u : Circle, f (dir (0 + (1 : ℝ) * u)) = f u := fun u => by simp [Circle.dir_coe]
  rw [winding_eq_mapDegree (f.continuous.congr fun u => (h u).symm)]
  exact congrArg Circle.mapDegree (ContinuousMap.ext fun u => (h u).symm)

end Published2.Links.Plane
