/-
Vector fields on a punctured surface as smooth sections of the tangent bundle.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# Smooth vector fields on a punctured surface

A vector field on a punctured surface that is smooth in all charts is a smooth section of the
tangent bundle.

## Main result

* `FarFloer.Taubes.IsSurfaceField.contMDiffOn`
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ}

/-- The vector field is smooth as a section of the tangent bundle. -/
theorem IsSurfaceField.contMDiffOn [T1Space v.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain]
    (hX : IsSurfaceField v σ l X) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, ℂ) v.Domain)) v.interior := by
  intro z₀ hz₀
  have h0 : (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior ∈ 𝓝 (chartAt ℂ z₀ z₀) :=
    ((chartAt ℂ z₀).symm.isOpen_inter_preimage isOpen_punctured).mem_nhds
      ⟨mem_chart_target ℂ z₀, by simpa using hz₀⟩
  have h1 := ((hX.contDiffOn z₀).contDiffAt h0).contMDiffAt
  refine (Bundle.contMDiffAt_section _).2 ?_ |>.contMDiffWithinAt
  refine ((h1.comp z₀ contMDiffAt_extChartAt).congr_of_eventuallyEq ?_)
  filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀)] with z hz
  have h2 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, ℂ)) hz
  have h3 (y : v.Domain) (hy : y = z) :
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) y) (X y) =
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).continuousLinearMapAt ℝ z (X z) := by
    rw [hy, h2]
    rfl
  refine Eq.trans ?_ (h3 _ ((chartAt ℂ z₀).left_inv hz)).symm
  rw [Bundle.Trivialization.continuousLinearMapAt_apply]
  exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem _ hz) _).symm

end FarFloer.Taubes
