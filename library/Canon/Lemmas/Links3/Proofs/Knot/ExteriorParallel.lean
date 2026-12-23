import Canon.Lemmas.Knot.ExteriorParallel
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.TubeTopology
import Canon.Published3.Knot.PeripheralCurve
import Canon.Published3.Knot.SolidTorusMap

/-!
# The parallel of a tube in the exterior

The solid torus of a component of a link is an official tube of the component. The parallel of the
component, as a loop in the exterior of the link, is the official loop on the boundary torus that
winds once along the component and not round it.

## Main results

* `Published3.Links.ExteriorParallel.isTube_solidTorusMap`
* `Published3.Links.ExteriorParallel.exterior_subset`
* `Published3.Links.ExteriorParallel.exteriorParallelLoop_map`
-/

open scoped Manifold

namespace Published3.Links.ExteriorParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The solid torus of a component of a link is a tube of this component. -/
theorem isTube_solidTorusMap (T : Knot.Tube L) (i : Fin n) :
    Knot.IsTube (Set.range (L i)) (solidTorusMap T i) := by
  have := L.t2Space
  refine Knot.IsTube.of_isEmbedding ((T.isClosedEmbedding_solidTorusMap i).isEmbedding.comp
    (Homeomorph.prodComm _ _).isEmbedding) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Complex.arg (p.1 : ℂ), (T.core i _).symm.trans
      (congrArg (fun w : ℂ => T i (Complex.arg (p.1 : ℂ), w)) (Eq.symm hp))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(Circle.exp t, ⟨0, Metric.mem_closedBall_self zero_le_one⟩), rfl,
      (T.apply_arg_exp i t 0).trans (T.core i t)⟩

/-- The exterior of a tube of a link misses every component. -/
theorem exterior_subset (T : Knot.Tube L) (i : Fin n) : T.exterior ⊆ (Set.range (L i))ᶜ := by
  rintro _ hx ⟨t, rfl⟩
  rw [← T.core i t] at hx
  exact absurd (T.apply_mem_exterior_iff.1 hx) (by simp)

/-- **The parallel of a component** in the exterior of the link is, in the complement of the
component, the official loop that winds once along the tube and not round it. -/
theorem exteriorParallelLoop_map (T : Knot.Tube L) (i : Fin n) (s : unitInterval) :
    Set.inclusion (exterior_subset T i) (T.exteriorParallelLoop i s) =
      peripheralLoop (isTube_solidTorusMap T i) (1, 1) 0 1 s := by
  refine Subtype.ext ?_
  change T i (2 * Real.pi * s, 1) = T i (Complex.arg (1 * Circle.exp _ : Circle), _)
  rw [one_mul, T.apply_arg_exp]
  simp [Knot.torusInclusion]

end Published3.Links.ExteriorParallel
