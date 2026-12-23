/-
Parametrisations of regular zero sets.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Regular zero sets

Near a point where the derivative is onto, the zero set of a holomorphic map has a holomorphic
parametrisation, whose derivative has the kernel as range.

## Main results

* `FurtherTheory.LagrangianFloer.exists_isParametrisation_zeroSet`
-/

open Set Function Filter Module Topology
open FarTopology.SkeinFloer (IsParametrisation)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {V Y E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Regular zero sets are parametrised.** -/
theorem exists_isParametrisation_zeroSet {F : V → Y} {a : V}
    (hdim : finrank ℂ E + finrank ℂ Y = finrank ℂ V) (hF : AnalyticAt ℂ F a) (h0 : F a = 0)
    (hs : Surjective (fderiv ℂ F a)) :
    ∃ ψ : E → V, IsParametrisation {v | F v = 0} a ψ ∧
      ∀ v, fderiv ℂ F a v = 0 ↔ ∃ u, fderiv ℂ ψ 0 u = v := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  set D := fderiv ℂ F a with hD
  let K : Submodule ℂ V := LinearMap.ker (D : V →ₗ[ℂ] Y)
  have hK : finrank ℂ E = finrank ℂ K := by
    have h : finrank ℂ (LinearMap.range (D : V →ₗ[ℂ] Y)) + finrank ℂ K = finrank ℂ V :=
      LinearMap.finrank_range_add_finrank_ker (D : V →ₗ[ℂ] Y)
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    omega
  obtain ⟨q, hq⟩ := K.exists_isCompl
  let i : E →ₗ[ℂ] V := K.subtype ∘ₗ (LinearEquiv.ofFinrankEq E K hK).toLinearMap
  have hi : Injective i := K.injective_subtype.comp (LinearEquiv.injective _)
  have hri : LinearMap.range i = K := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hiq : IsCompl (LinearMap.range i) q := hri ▸ hq
  let P : V →L[ℂ] E := (LinearMap.linearProjOfIsCompl q i hi hiq).toContinuousLinearMap
  let φ : ImplicitFunctionData ℂ V Y E :=
    { leftFun := F
      leftDeriv := D
      rightFun := fun v => P (v - a)
      rightDeriv := P
      pt := a
      hasStrictFDerivAt_leftFun := hF.hasStrictFDerivAt
      hasStrictFDerivAt_rightFun := P.hasStrictFDerivAt.comp a (hasStrictFDerivAt_sub_const a)
      range_leftDeriv := LinearMap.range_eq_top.2 hs
      range_rightDeriv := LinearMap.range_eq_top.2 fun u =>
        ⟨i u, LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ _⟩
      isCompl_ker := by
        have h : LinearMap.ker (P : V →ₗ[ℂ] E) = q := LinearMap.ker_linearProjOfIsCompl q i hi hiq
        exact h.symm ▸ hq }
  have hr : φ.rightFun φ.pt = 0 := by simp [φ]
  have hl : φ.leftFun φ.pt = 0 := h0
  have hmap : map (φ.implicitFunction 0) (𝓝 0) = 𝓝[{v | F v = 0}] a := by
    have h := φ.map_implicitFunction_nhdsWithin_preimage univ
    rw [preimage_univ, nhdsWithin_univ, univ_inter, hr, hl] at h
    exact h
  have hd := fun (u : E) (v : V) => φ.fderiv_implicitFunction_apply_eq_iff (x := u) (y := v)
  rw [hr, hl] at hd
  refine ⟨φ.implicitFunction 0, ⟨?_, ?_, ?_, ?_, hmap.ge⟩, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · have h := φ.contDiffAt_implicitFunction (n := ω) hF.contDiffAt
      (P.contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const)) (by simp)
    rw [show φ.prodFun φ.pt = (0, 0) from Prod.ext hl hr] at h
    exact (h.comp (0 : E) (contDiffAt_const.prodMk contDiffAt_id)).analyticAt
  · have h := φ.implicitFunction_apply_image.self_of_nhds
    rwa [hl, hr] at h
  · exact fun u u' h => ((hd u _).1 h).2.symm.trans ((hd u' _).1 rfl).2
  · have h : {v | F v = 0} ∈ map (φ.implicitFunction 0) (𝓝 0) := hmap ▸ self_mem_nhdsWithin
    exact h
  · exact ⟨P v, (hd _ _).2 ⟨hv, rfl⟩⟩
  · rintro ⟨u, rfl⟩
    exact ((hd _ _).1 rfl).1

end FurtherTheory.LagrangianFloer

end
