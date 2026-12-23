/-
Homeomorphisms with invertible complex derivatives are charts.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InjectiveChart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Charts from complex differentiable homeomorphisms

## Main results

* `FurtherTheory.LagrangianFloer.mem_maximalAtlas_of_injective_mfderiv`: a homeomorphism from an
  open subset of a complex manifold to an open subset of the model space is biholomorphic when its
  derivatives are injective.
-/

open Topology Set Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- A homeomorphism between open sets with injective complex derivatives is biholomorphic. -/
theorem mem_maximalAtlas_of_injective_mfderiv {e : OpenPartialHomeomorph M E}
    (hi : ∀ x ∈ e.source, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x)) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M := by
  have := FiniteDimensional.complete ℂ E
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω e e.source :=
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source fun x hx =>
      (mdifferentiableAt_of_mfderiv_injective (hi x hx)).mdifferentiableWithinAt
  refine e.mem_maximalAtlas_of_contMDiffOn h1 fun y hy => ?_
  have hx : e.symm y ∈ e.source := e.map_target hy
  set c := chartAt E (e.symm y)
  have hc : e.symm y ∈ c.source := mem_chart_source E _
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M := IsManifold.chart_mem_maximalAtlas _
  -- the chart composed with the homeomorphism
  let f := c.symm.trans e
  have ha : c (e.symm y) ∈ f.source := ⟨c.map_source hc, by
    show c.symm (c (e.symm y)) ∈ e.source
    rwa [c.left_inv hc]⟩
  have hfa : f (c (e.symm y)) = y := (congrArg e (c.left_inv hc)).trans (e.right_inv hy)
  have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (c (e.symm y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hca (c.map_source hc)
  have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e (c.symm (c (e.symm y))) :=
    h1.contMDiffAt (e.open_source.mem_nhds ha.2)
  have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f (c (e.symm y)) := he.comp _ hs
  have hm := mfderiv_comp (c (e.symm y)) (he.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have hj : Injective (fderiv ℂ f (c (e.symm y))) := by
    have hcm : c.MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hca).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hca).mdifferentiableOn (by simp)⟩
    rw [← mfderiv_eq_fderiv]
    exact hm ▸ (hi _ ha.2).comp (hcm.symm.mfderiv_injective (c.map_source hc))
  obtain ⟨f', hf'⟩ := exists_equiv_of_injective hj
  have hy' : y ∈ f.target := hfa ▸ f.map_source ha
  have hfs : f.symm y = c (e.symm y) := rfl
  have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f.symm y := (f.contDiffAt_symm hy' (f₀' := f')
    (by rw [hf', hfs]; exact (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
    (by rw [hfs]; exact hf.contDiffAt)).contMDiffAt
  refine ((ContMDiffAt.comp y (g := c.symm) (by rwa [hfs]) h).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [(e.continuousAt_symm hy) (c.open_source.mem_nhds hc)] with z hz
  exact (c.left_inv hz).symm

end FurtherTheory.LagrangianFloer

end
