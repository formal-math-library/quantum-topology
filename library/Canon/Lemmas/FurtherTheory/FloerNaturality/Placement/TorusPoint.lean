/-
A point of the torus is rigid.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.RigidPoints
import Canon.Lemmas.RiemannSurface.AngleTorusSurface

/-!
# A point of the torus

The torus of two angles carries a holomorphic form without zeros, whose primitives are the charts.
So every function on the torus with at most one simple pole is constant.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isRigid_torusPoint`: a point of the torus is rigid.
-/

open Filter Set Topology Function FloerAnalysis.Diag HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- The charts of the torus of two angles are primitives of one form. -/
theorem isPrimitiveSystem_chartAt :
    IsPrimitiveSystem fun x : AngleTorus => (chartAt ℂ x : AngleTorus → ℂ) := fun x => by
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  refine ⟨(contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas x)
    hy).mdifferentiableAt (by simp), ?_⟩
  have he : ∀ w : ℂ, (chartAt ℂ x).symm w = AngleTorus.proj (w +
      (((x.1 : ℂ).arg : ℂ) + ((x.2 : ℂ).arg : ℂ) * Complex.I)) := AngleTorus.chart_symm_eq_proj x
  set a : ℂ := ((x.1 : ℂ).arg : ℂ) + ((x.2 : ℂ).arg : ℂ) * Complex.I
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj y (chartAt ℂ x y + a) (by
    rw [← he, (chartAt ℂ x).left_inv hy]
    exact mem_chart_source ℂ y)
  have hlim : Tendsto (fun z => chartAt ℂ x z + a) (𝓝 y) (𝓝 (chartAt ℂ x y + a)) :=
    ((chartAt ℂ x).continuousAt hy).add continuousAt_const
  refine ⟨a + c, ?_⟩
  filter_upwards [hlim.eventually hc, (chartAt ℂ x).open_source.mem_nhds hy] with z hz hzs
  rwa [← he, (chartAt ℂ x).left_inv hzs, add_assoc] at hz

/-- **A point of the torus is rigid.** -/
theorem isRigid_torusPoint (p : Fin 1 → AngleTorus) : IsRigid p := by
  refine isRigid_of_det_ne_zero (injective_of_subsingleton p)
    (fun _ => isPrimitiveSystem_chartAt) ?_
  have h : coordDeriv (chartAt ℂ (p 0)) (p 0) = 1 := by
    have hev : (chartAt ℂ (p 0) : AngleTorus → ℂ) ∘ (chartAt ℂ (p 0)).symm =ᶠ[𝓝 (chartAt ℂ (p 0)
        (p 0))] id := by
      filter_upwards [(chartAt ℂ (p 0)).open_target.mem_nhds (mem_chart_target ℂ (p 0))] with w hw
        using (chartAt ℂ (p 0)).right_inv hw
    rw [coordDeriv, hev.deriv_eq, deriv_id]
  rw [Matrix.det_fin_one, Matrix.of_apply, h]
  exact one_ne_zero

end FurtherTheory.FloerNaturality.Placement

end
