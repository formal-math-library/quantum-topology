/-
The cube of the resolutions of a plane diagram beside a Hopf link with its arc.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeExists
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.LoopCube

/-!
# The cube of a plane diagram

The resolutions of a plane diagram, beside a Hopf link with its arc, are a cube of links in the
3-sphere.

## Main result

* `FurtherProofs.SingularCube.exists_isPlanarAt`
-/

open Diagram Set

namespace FurtherProofs.SingularCube

/-- **The resolutions of a plane diagram** beside a Hopf link with its arc are a cube of links in
the 3-sphere. -/
theorem exists_isPlanarAt {P : PD} {o : P.Orientation} {k : ℕ} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hM : P.IsMarking o D comp par) :
    ∃ (X : SaddleCube P.numCrossings) (C : PlanarCube P.addLoop (Sum.inr (Fin.last _))),
      X.IsPlanarAt C id id (Diffeomorph.refl _ _ _) := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  obtain ⟨ε, hε, a, -, H⟩ := exists_planarCube_addLoop hL hM
  have hx := hM.2.2.2.2.1
  obtain ⟨φ, hφ, h0, hd⟩ := exists_isChartSystem hL (fun c => hx.mapsTo (mem_univ c))
    (injOn_univ.1 hx.injOn) hε
  obtain ⟨-, C, -⟩ := H φ hφ h0 fun c q => (h0 c).symm ▸ hd c q
  obtain ⟨X, hball, hlink, harc⟩ := C.isChartSystem.isBallSystem.exists_saddleCube C.isStrandChart
    fun i q _ w _ h => disjoint_left.1 (C.disjoint_range i) (mem_range_self _) ⟨q, h⟩
  refine ⟨X, C, ⟨fun x => Manifold.Orientation.preservesAt_id _ x, fun i q _ => hball i q,
    fun v => ?_, fun v => image_congr fun s _ => harc _ s⟩⟩
  refine (hlink v).trans ?_
  rw [← C.carrier_eq]
  exact (image_id _).symm

end FurtherProofs.SingularCube
