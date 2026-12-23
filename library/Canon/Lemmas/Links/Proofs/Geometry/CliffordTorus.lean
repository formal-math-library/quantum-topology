import Canon.Lemmas.Knot.CliffordCurves
import Canon.Published3.Topology.CliffordTorus

/-!
# The parametrisation of the Clifford torus

The standard parametrisation `(u, v) ↦ (u, v) / √2` of the Clifford torus in the 3-sphere is defined
as `Published3.cliffordTorusMap`, on pairs of unit complex numbers, and as `Knot.cliffordMap`, with
two arguments. The two maps are equal. So `Knot.cliffordMap` is a parametrisation of the official
Clifford torus `Published3.cliffordTorus`.

## Main results

* `Published.Links.CliffordTorus.cliffordMap_eq`: the two parametrisations agree.
* `Published.Links.CliffordTorus.mem_cliffordTorus_iff`: the points of the Clifford torus are the
  values of `Knot.cliffordMap`.
-/

namespace Published.Links.CliffordTorus

/-- **The two parametrisations of the Clifford torus agree**: `Knot.cliffordMap` at `u` and `v` is
`Published3.cliffordTorusMap` at the pair `(u, v)`. -/
theorem cliffordMap_eq (u v : Circle) :
    Knot.cliffordMap u v = Published3.cliffordTorusMap (u, v) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Knot.cliffordMap_apply u v
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- A point of the 3-sphere is on the official Clifford torus if and only if it is a value of
`Knot.cliffordMap`. -/
theorem mem_cliffordTorus_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Published3.cliffordTorus ↔ ∃ u v, Knot.cliffordMap u v = x := by
  constructor
  · intro hx
    obtain ⟨⟨u, v⟩, h⟩ := Published3.cliffordTorusHomeomorph.surjective ⟨x, hx⟩
    exact ⟨u, v, (cliffordMap_eq u v).trans (congrArg Subtype.val h)⟩
  · rintro ⟨u, v, rfl⟩
    rw [cliffordMap_eq]
    exact (Published3.cliffordTorusHomeomorph (u, v)).2

end Published.Links.CliffordTorus
