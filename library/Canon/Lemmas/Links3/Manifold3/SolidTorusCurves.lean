/-
Simple closed curves in the solid torus.
-/
import Canon.Surface.Curve
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Hausdorff

/-!
# Simple closed curves in the solid torus

* `Published3.isSimpleClosedCurve_graph`: the graph of a map of the circle into the disc.
* `Published3.isSimpleClosedCurve_meridian`: the boundary circle of a disc `D² × {1}`.
-/

open Metric Set Topology

namespace Published3

/-- The graph of a continuous map of the circle into the disc is a simple closed curve: it runs once
along the solid torus. -/
theorem isSimpleClosedCurve_graph {φ : Circle → closedBall (0 : ℂ) 1} (hφ : Continuous φ) :
    Surface.IsSimpleClosedCurve {p : closedBall (0 : ℂ) 1 × Circle | p.1 = φ p.2} := by
  refine ⟨fun w => (φ w, w), IsEmbedding.of_comp (by fun_prop) continuous_snd IsEmbedding.id, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The boundary circle of the disc `D² × {1}` is a simple closed curve. -/
theorem isSimpleClosedCurve_meridian : Surface.IsSimpleClosedCurve
    {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 1} := by
  refine ⟨fun z => (⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩, 1),
    IsEmbedding.of_comp (by fun_prop) (continuous_subtype_val.comp continuous_fst)
      IsEmbedding.subtypeVal, ?_⟩
  ext ⟨z, w⟩
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
    exact ⟨u.norm_coe, rfl⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

end Published3
