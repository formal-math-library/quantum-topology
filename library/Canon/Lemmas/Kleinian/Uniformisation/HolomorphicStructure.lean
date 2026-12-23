/-
The complex structure of a complex curve, read on the underlying real surface.
-/
import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The complex structure of a complex curve

A surface whose changes of coordinates are holomorphic has the complex structure that multiplies
tangent vectors by `i` in every chart.  The real differential of a holomorphic map of such
surfaces commutes with it.

## Main results

* `Kleinian.Uniformisation.exists_mul_I_structure`: the structure.
* `Kleinian.Uniformisation.mfderiv_real_mul_I`: holomorphic maps commute with it.
-/

open Bundle Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

/-- On a complex curve, multiplication of tangent vectors by `i` is a complex structure of the
underlying real surface. -/
theorem exists_mul_I_structure (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] :
    ∃ X : Surface.ComplexStructure ℂ S, ∀ (x : S) (v : ℂ), @Eq ℂ (X.J x v) (Complex.I * v) := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) Complex.I
  have hL : ∀ v, L v = Complex.I * v := fun v => rfl
  refine ⟨⟨fun _ => L, fun x₀ => ?_, fun x => ContinuousLinearMap.ext fun v => ?_⟩, fun x v => hL v⟩
  · refine (contMDiffAt_section x₀).2 ((contMDiffAt_const (c := L)).congr_of_eventuallyEq ?_)
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) x₀] with x hx
    have hx' := mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) x
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simpa using hx),
      TangentBundle.symmL_trivializationAt_eq_core (by simpa using hx)]
    show tangentCoordChange 𝓘(ℝ, ℂ) x x₀ x (L (tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x v)) = L v
    rw [hL, hL, FloerAnalysis.Diag.tangentCoordChange_apply_eq ⟨hx', hx⟩,
      ← smul_eq_mul, map_smul, ← FloerAnalysis.Diag.tangentCoordChange_apply_eq ⟨hx', hx⟩,
      tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩, tangentCoordChange_self hx, smul_eq_mul]
  · have key : ∀ w : ℂ, L (L w) = -w := fun w => by
      rw [hL, hL, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    exact key v

/-- The real differential of a holomorphic map of complex curves commutes with multiplication by
`i`. -/
theorem mfderiv_real_mul_I {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (v : ℂ) :
    @Eq ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (Complex.I * v))
      (Complex.I * @id ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f x).restrictScalars ℝ) :=
    ⟨hf.hasMFDerivAt.1, hf.hasMFDerivAt.2.restrictScalars ℝ⟩
  let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have key : ∀ w : ℂ, A (Complex.I * w) = Complex.I * A w := fun w => by
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h.mfderiv]
  exact key v

end Kleinian.Uniformisation

end
