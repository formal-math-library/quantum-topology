/-
Injective holomorphic maps with invertible derivatives are inverses of charts.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Charts from injective holomorphic maps
-/

open Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] {φ : E → M}

/-- The map read in the chart at a value, with its derivative. -/
theorem hasFDerivAt_chartAt_comp {a : E} (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ a) :
    HasFDerivAt (chartAt E (φ a) ∘ φ) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ a : E →L[ℂ] E) a := by
  have h := (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have h' : HasFDerivWithinAt (chartAt E (φ a) ∘ φ)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ a : E →L[ℂ] E) univ a := by
    simpa [writtenInExtChartAt, mfld_simps, chartAt_self_eq] using h
  exact h'.hasFDerivAt univ_mem

theorem contDiffAt_chartAt_comp {a : E} (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ a) :
    ContDiffAt ℂ ω (chartAt E (φ a) ∘ φ) a := by
  have h := (contMDiffAt_iff_target.1 hφ).2
  simpa [mfld_simps] using h.contDiffAt

variable [FiniteDimensional ℂ E]

/-- An injective derivative is invertible. -/
theorem exists_equiv_of_injective {f : E →L[ℂ] E} (h : Function.Injective f) :
    ∃ f' : E ≃L[ℂ] E, (f' : E →L[ℂ] E) = f :=
  ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap h).toContinuousLinearEquiv, by ext; rfl⟩

/-- A holomorphic map with an injective derivative is open. -/
theorem map_nhds_eq_of_injective {a : E} (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ a)
    (hd : Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ a)) : map φ (𝓝 a) = 𝓝 (φ a) := by
  obtain ⟨f', hf'⟩ := exists_equiv_of_injective (E := E) hd
  have := FiniteDimensional.complete ℂ E
  let c := chartAt E (φ a)
  have hs : φ a ∈ c.source := mem_chart_source E (φ a)
  have h : map (c ∘ φ) (𝓝 a) = 𝓝 (c (φ a)) :=
    ((contDiffAt_chartAt_comp hφ).hasStrictFDerivAt' (hf' ▸ hasFDerivAt_chartAt_comp hφ)
      (by simp)).map_nhds_eq_of_equiv
  have e : φ =ᶠ[𝓝 a] c.symm ∘ c ∘ φ := by
    filter_upwards [hφ.continuousAt (c.open_source.mem_nhds hs)] with x hx
    exact (c.left_inv hx).symm
  rw [map_congr e, ← map_map, h, c.symm.map_nhds_eq (c.map_source hs), c.left_inv hs]

/-- An injective holomorphic map with injective derivatives on an open set is the inverse of a
chart. -/
theorem exists_chart [IsManifold 𝓘(ℂ, E) ω M] {T : Set E} (hT : IsOpen T)
    (hφ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ T)
    (hi : InjOn φ T) (hd : ∀ a ∈ T, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ a)) :
    ∃ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M ∧ e.target = T ∧
      ⇑e.symm = φ := by
  have hat : ∀ a ∈ T, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ a := fun a ha =>
    (hφ a ha).contMDiffAt (hT.mem_nhds ha)
  have ho : IsOpenMap (T.domRestrict φ) := isOpenMap_iff_nhds_le.2 fun a => by
    have h := map_nhds_eq_of_injective (hat a a.2) (hd a a.2)
    rw [← map_nhds_subtype_coe_eq_nhds a.2 (hT.mem_nhds a.2), map_map] at h
    exact h.ge
  let e₀ : OpenPartialHomeomorph E M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.bijOn_image.toPartialEquiv) hφ.continuousOn ho hT
  refine ⟨e₀.symm, e₀.symm.mem_maximalAtlas_of_contMDiffOn (fun y hy => ?_) hφ, rfl, rfl⟩
  have := FiniteDimensional.complete ℂ E
  have ha : e₀.symm y ∈ T := e₀.map_target hy
  have hy' : φ (e₀.symm y) = y := e₀.right_inv hy
  obtain ⟨f', hf'⟩ := exists_equiv_of_injective (E := E) (hd _ ha)
  let f := e₀.trans (chartAt E (φ (e₀.symm y)))
  have hs : φ (e₀.symm y) ∈ (chartAt E (φ (e₀.symm y))).source := mem_chart_source E _
  have hs' : y ∈ (chartAt E (φ (e₀.symm y))).source :=
    (congrArg (· ∈ (chartAt E (φ (e₀.symm y))).source) hy').mp hs
  have hfs : e₀.symm y ∈ f.source := ⟨ha, hs⟩
  have hfa : f.symm (f (e₀.symm y)) = e₀.symm y := f.left_inv hfs
  have h : ContDiffAt ℂ ω f.symm (f (e₀.symm y)) :=
    f.contDiffAt_symm (f.map_source hfs)
      (by rw [hfa, hf']; exact hasFDerivAt_chartAt_comp (hat _ ha))
      (by rw [hfa]; exact contDiffAt_chartAt_comp (hat _ ha))
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E (φ (e₀.symm y))) y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hs'
  refine ContMDiffAt.contMDiffWithinAt
    ((ContMDiffAt.comp y (g := f.symm) ?_ hc).congr_of_eventuallyEq ?_)
  · have e : f (e₀.symm y) = chartAt E (φ (e₀.symm y)) y := congrArg _ hy'
    rw [← e]
    exact h.contMDiffAt
  · have ho : e₀.target ∩ (chartAt E (φ (e₀.symm y))).source ∈ 𝓝 y :=
      (e₀.open_target.inter (chartAt E (φ (e₀.symm y))).open_source).mem_nhds ⟨hy, hs'⟩
    filter_upwards [ho] with z hz
    exact congrArg e₀.symm ((chartAt E (φ (e₀.symm y))).left_inv hz.2).symm

end FurtherTheory.LagrangianFloer

end
