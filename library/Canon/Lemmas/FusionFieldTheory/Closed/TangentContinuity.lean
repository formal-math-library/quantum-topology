/-
Continuity of vectors in the tangent bundle read through an injective linear map.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Tangent vectors read through an injective map

A fibrewise injective continuous linear map from the tangent bundle to a space of finite
dimension detects continuity: tangent vectors at continuously varying points whose values
vary continuously vary continuously in the tangent bundle. The differentials of a smooth
family of maps depend continuously on the time and the tangent vector.

## Main results

* `FusionFieldTheory.continuous_mk_of_comp_injective`: the first statement.
* `FusionFieldTheory.continuous_mfderiv_family`: the second.
-/

open Bundle Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A fibrewise injective continuous linear map detects continuity of tangent vectors. -/
theorem continuous_mk_of_comp_injective {L : ∀ m : M, TangentSpace I m →ₗ[ℝ] W}
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle I M => L ξ.1 ξ.2) {Z : Type*} [TopologicalSpace Z]
    {x : Z → M} (hx : Continuous x) {v : ∀ z, TangentSpace I (x z)}
    (hv : Continuous fun z => L (x z) (v z)) :
    Continuous fun z => (⟨x z, v z⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  let e := trivializationAt E (TangentSpace I) (x z₀)
  have hz₀ : x z₀ ∈ e.baseSet := mem_baseSet_trivializationAt E _ (x z₀)
  refine (FiberBundle.continuousAt_totalSpace E _).2 ⟨hx.continuousAt, ?_⟩
  change ContinuousAt (fun z => (e ⟨x z, v z⟩).2) z₀
  -- the map read in the trivialisation, and a left inverse at the point
  let C : M → E →L[ℝ] W := fun m => LinearMap.toContinuousLinearMap
    ((L m).comp (e.symmL ℝ m).toLinearMap)
  have hC : ∀ a, ContinuousOn (fun m => C m a) e.baseSet := fun a => by
    refine (hLc.comp_continuousOn (e.continuousOn_symm_prodMk_left (v := a))).congr fun m hm => ?_
    change L m (e.symmL ℝ m a) = L _ (e.toOpenPartialHomeomorph.symm (m, a)).2
    rw [e.symmL_apply hm, ← e.mk_symm hm]
  have hinj : Function.Injective (C (x z₀)) := fun a b h => by
    have h' := congrArg (e.continuousLinearMapAt ℝ (x z₀)) (hL (x z₀) h)
    exact ((e.continuousLinearMapAt_symmL hz₀ a).symm.trans h').trans
      (e.continuousLinearMapAt_symmL hz₀ b)
  obtain ⟨ρ, hρ⟩ := (C (x z₀)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let ρc : W →L[ℝ] E := LinearMap.toContinuousLinearMap ρ
  let N : M → E →L[ℝ] E := fun m => ρc.comp (C m)
  have hN : ContinuousOn N e.baseSet := continuousOn_clm_apply.2 fun a =>
    ρc.continuous.comp_continuousOn (hC a)
  have hN1 : N (x z₀) = 1 := ContinuousLinearMap.ext fun a => LinearMap.congr_fun hρ a
  have hNz : ContinuousAt (fun z => N (x z)) z₀ :=
    (hN.continuousAt (e.open_baseSet.mem_nhds hz₀)).comp hx.continuousAt
  have hval : ∀ᶠ z in 𝓝 z₀,
      Ring.inverse (N (x z)) (ρc (L (x z) (v z))) = (e ⟨x z, v z⟩).2 := by
    filter_upwards [hx.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hz₀),
      hNz.preimage_mem_nhds (Units.isOpen.mem_nhds (hN1 ▸ isUnit_one))] with z hz hu
    have hu' : IsUnit (N (x z)) := hu
    have hv' : ρc (L (x z) (v z)) = N (x z) (e.continuousLinearMapAt ℝ (x z) (v z)) := by
      change ρc (L (x z) (v z)) = ρc (L (x z) (e.symmL ℝ (x z) _))
      rw [e.symmL_continuousLinearMapAt hz]
    rw [hv', ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ hu', one_apply_eq_self, e.continuousLinearMapAt_apply ℝ,
      e.coe_linearMapAt_of_mem hz]
  refine ContinuousAt.congr ?_ hval
  refine ContinuousAt.clm_apply ?_ (ρc.continuous.comp hv).continuousAt
  obtain ⟨u, hu⟩ : IsUnit (N (x z₀)) := hN1 ▸ isUnit_one
  exact (show ContinuousAt Ring.inverse (N (x z₀)) from
    hu ▸ NormedRing.inverse_continuousAt u).comp (f := fun z => N (x z)) hNz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- The differentials of a smooth family of maps are continuous in the time and the vector. -/
theorem continuous_mfderiv_family {J : F → M → V}
    (hJ : ContMDiff (𝓘(ℝ, F).prod I) 𝓘(ℝ, V) 1 (fun q : F × M => J q.1 q.2)) :
    Continuous fun q : F × TangentBundle I M => mfderiv I 𝓘(ℝ, V) (J q.1) q.2.1 q.2.2 := by
  have h0 : Continuous fun q : F × TangentBundle I M =>
      (((⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, F) F), q.2)) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
      (f := fun q : F × TangentBundle I M => ((q.1, (0 : F)) : ModelProd F F))
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
  have h1 := ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, F)) (M := F) (I' := I) (M' := M)
    (n := 0)).continuous).comp h0
  refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
    ((hJ.continuous_tangentMap le_rfl).comp h1)).congr fun q => ?_
  change mfderiv (𝓘(ℝ, F).prod I) 𝓘(ℝ, V) (fun p : F × M => J p.1 p.2) (q.1, q.2.1)
    ((0 : F), q.2.2) = _
  refine (mfderiv_prod_eq_add_apply (hJ.mdifferentiableAt (by simp))).trans ?_
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

end FusionFieldTheory
