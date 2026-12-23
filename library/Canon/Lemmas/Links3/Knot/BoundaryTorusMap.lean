/-
The boundary torus of a tube of a link, as the image of `S¹ × S¹`.
-/
import Canon.Lemmas.Knot.TubeTopology

/-!
# The map of `S¹ × S¹` onto a boundary torus of a tube

For a tube `T` of a link, the map `(z, w) ↦ T i (arg z, w)` of the torus `S¹ × S¹` is a continuous
bijection onto the `i`-th boundary torus.

## Main results

* `Published3.mem_boundaryTorus`, `Published3.bijective_boundaryTorusMap`,
  `Published3.continuous_boundaryTorusMap`.
-/

open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The points `T i (arg z, w)` with `z`, `w` on the unit circle lie on the boundary torus. -/
theorem mem_boundaryTorus (T : Knot.Tube L) (i : Fin n) (p : Circle × Circle) :
    T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) ∈ T.boundaryTorus i :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, p.2.norm_coe⟩

/-- Every point of the boundary torus is `T i (arg z, w)` for exactly one pair of points `z`, `w` of
the unit circle. -/
theorem bijective_boundaryTorusMap (T : Knot.Tube L) (i : Fin n) :
    Function.Bijective fun p : Circle × Circle =>
      (⟨T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), mem_boundaryTorus T i p⟩ : T.boundaryTorus i) := by
  refine ⟨fun p q h => ?_, ?_⟩
  · have h' := (T.solidTorusMap_eq_iff
      (x := (⟨(p.2 : ℂ), mem_closedBall_zero_iff.2 p.2.norm_coe.le⟩, p.1))
      (y := (⟨(q.2 : ℂ), mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩, q.1))).1
      (congrArg Subtype.val h)
    simpa [Prod.ext_iff, Circle.ext_iff, and_comm] using h'
  · rintro ⟨_, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext (T.apply_arg_exp i t w)⟩

/-- The point `T i (arg z, w)` depends continuously on the points `z`, `w` of the unit circle. -/
theorem continuous_boundaryTorusMap (T : Knot.Tube L) (i : Fin n) :
    Continuous fun p : Circle × Circle =>
      (⟨T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), mem_boundaryTorus T i p⟩ : T.boundaryTorus i) := by
  have h : Continuous fun p : Circle × Circle =>
      ((⟨(p.2 : ℂ), mem_closedBall_zero_iff.2 p.2.norm_coe.le⟩ : Metric.closedBall (0 : ℂ) 1),
        p.1) := by
    fun_prop
  exact ((T.continuous_solidTorusMap i).comp h).subtype_mk _

end Published3
