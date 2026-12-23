/-
The form of a Lipschitz foliation satisfies the integrability condition almost everywhere.
-/
import Canon.Lemmas.Manifold.TorusDuality
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzForm

/-!
# The integrability of Lipschitz forms

A Lipschitz one-form `α` whose kernel is tangent to surfaces through all points satisfies
`α ∧ dα = 0` at every point at which it is differentiable, so almost everywhere.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)
open Manifold.LocalCohomology (chartForm_formInChartB)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

/-- If `a` vanishes on a surface, then `a ∧ da = 0` at the points of the surface at which `a` is
differentiable. -/
theorem wedgeOneAt_extDeriv_eq_zero {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {s : Plane → Space3}
    (ha : DifferentiableAt ℝ a (s 0)) (hs : ContDiffAt ℝ 2 s 0)
    (hi : Function.Injective (fderiv ℝ s 0))
    (h : ∀ᶠ u in 𝓝 0, ∀ v, a (s u) (fun _ => fderiv ℝ s u v) = 0) :
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a (s 0)) (extDeriv a (s 0)) = 0 := by
  have h1 : (fun u => (a (s u)).compContinuousLinearMap (fderiv ℝ s u)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h] with u hu
    ext v
    refine Eq.trans ?_ (hu (v 0))
    exact congrArg (a (s u)) (funext fun j => by fin_cases j; rfl)
  have h2 : ∀ v : Fin 2 → Plane, extDeriv a (s 0) (fun i => fderiv ℝ s 0 (v i)) = 0 := fun v => by
    refine (DFunLike.congr_fun ((extDeriv_pullback ha hs (by simp)).symm.trans h1.extDeriv_eq)
      v).trans ?_
    rw [extDeriv, fderiv_fun_const]
    exact DFunLike.congr_fun
      (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Plane ℝ)) v
  by_contra hne
  have h3 : a (s 0) ≠ 0 := fun h0 => hne <| by
    ext v
    simp [Manifold.wedgeOneAt_apply, h0]
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 h3
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h4 : LinearIndependent ℝ (fun i => fderiv ℝ s 0 (e i)) :=
    e.linearIndependent.map' (fderiv ℝ s 0 : Plane →ₗ[ℝ] Space3) (LinearMap.ker_eq_bot.2 hi)
  have h5 : n 0 ∉ Submodule.span ℝ (range fun i => fderiv ℝ s 0 (e i)) := fun hm => hn <| by
    have h6 : Submodule.span ℝ (range fun i => fderiv ℝ s 0 (e i)) ≤
        LinearMap.range (fderiv ℝ s 0 : Plane →ₗ[ℝ] Space3) :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨e i, rfl⟩)
    obtain ⟨v, hv⟩ := h6 hm
    refine Eq.trans ?_ (h.self_of_nhds v)
    exact congrArg (a (s 0)) (funext fun j => by fin_cases j; exact hv.symm)
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_finCons.2 ⟨h4, h5⟩) (by simp)
  refine hne (ContinuousAlternatingMap.toAlternatingMap_injective
    ((AlternatingMap.map_basis_eq_zero_iff b _).1 ?_))
  refine (Manifold.wedgeOneAt_mul_apply_three _ _ b).trans ?_
  have h7 : ∀ i, a (s 0) ![fderiv ℝ s 0 (e i)] = 0 := fun i =>
    (congrArg (a (s 0)) (funext fun j => by fin_cases j; rfl)).trans (h.self_of_nhds (e i))
  have h8 : extDeriv a (s 0) ![fderiv ℝ s 0 (e 0), fderiv ℝ s 0 (e 1)] = 0 :=
    (congrArg (extDeriv a (s 0)) (funext fun j => by fin_cases j <;> rfl)).trans (h2 e)
  have e1 : b 1 = fderiv ℝ s 0 (e 0) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 1
  have e2 : b 2 = fderiv ℝ s 0 (e 1) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 2
  rw [Fin.sum_univ_three, e1, e2, h7, h7, zero_mul, zero_mul, add_zero, add_zero]
  refine mul_eq_zero_of_right _ ((congrArg (extDeriv a (s 0)) ?_).trans h8)
  rw [← e1, ← e2]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A Lipschitz form that vanishes on surfaces through all points near `x` satisfies `α ∧ dα = 0`
almost everywhere near `x`. -/
theorem IsLipschitzAt.volumeInChart_eq_zero {x : M} (h : IsLipschitzAt α x)
    (hσ : ∀ᶠ y in 𝓝 x, ∃ σ : Plane → M, σ 0 = y ∧ ContMDiffAt 𝓘(ℝ, Plane) (𝓡 3) 2 σ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡 3) σ 0) ∧ ∀ᶠ u in 𝓝 0, ∀ v : Plane,
        α (σ u) (fun _ => mfderiv 𝓘(ℝ, Plane) (𝓡 3) σ u v) = 0) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) x x) ⊓ ae volume, volumeInChart x α z = 0 := by
  rw [← extChartAt_to_inv (I := 𝓡 3) x] at hσ
  filter_upwards [h.eventually_differentiableAt,
    ((continuousAt_extChartAt_symm (I := 𝓡 3) x).eventually hσ).filter_mono inf_le_left,
    Eventually.filter_mono inf_le_left (extChartAt_target_mem_nhds (I := 𝓡 3) x)] with z hd hz hzt
  obtain ⟨σ, h0, h1, hi, h2⟩ := hz
  have hx : σ 0 ∈ (extChartAt (𝓡 3) x).source := h0 ▸ (extChartAt (𝓡 3) x).map_target hzt
  have hσx : ∀ᶠ u in 𝓝 0, σ u ∈ (extChartAt (𝓡 3) x).source :=
    h1.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓡 3) x).mem_nhds hx)
  have h3 : ∀ᶠ u in 𝓝 0, ∀ v, fderiv ℝ (extChartAt (𝓡 3) x ∘ σ) u v =
      tangentCoordChange (𝓡 3) (σ u) x (σ u) (mfderiv 𝓘(ℝ, Plane) (𝓡 3) σ u v) := by
    filter_upwards [hσx, (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 h1] with u hu hc v
    rw [extChartAt_source] at hu
    rw [← mfderiv_eq_fderiv, ← Manifold.mfderiv_extChartAt_eq_tangentCoordChange hu]
    exact DFunLike.congr_fun (mfderiv_comp u ((contMDiffAt_extChartAt' hu).mdifferentiableAt
      one_ne_zero) (hc.mdifferentiableAt two_ne_zero)) v
  have hs : (extChartAt (𝓡 3) x ∘ σ) 0 = z := by
    rw [Function.comp_apply, h0, (extChartAt (𝓡 3) x).right_inv hzt]
  rw [← hs] at hd ⊢
  refine wedgeOneAt_extDeriv_eq_zero hd ?_ (fun v w hvw => hi ?_) ?_
  · rw [extChartAt_source] at hx
    exact ((contMDiffAt_extChartAt' hx).comp 0 h1).contDiffAt
  · have h4 (w : Space3) : tangentCoordChange (𝓡 3) x (σ 0) (σ 0)
        (tangentCoordChange (𝓡 3) (σ 0) x (σ 0) w) = w := by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
    rw [h3.self_of_nhds, h3.self_of_nhds] at hvw
    exact (h4 _).symm.trans ((congrArg _ hvw).trans (h4 _))
  · filter_upwards [h2, h3, hσx] with u hu h3 hux v
    rw [h3, ← hu v]
    exact DFunLike.congr_fun (chartForm_formInChartB (I := 𝓡 3) x α hux) _

end FurtherProofs.TautFoliation
