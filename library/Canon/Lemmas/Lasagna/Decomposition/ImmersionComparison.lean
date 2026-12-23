/-
Two injective immersions of compact manifolds with the same image.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Comparison of injective immersions with the same image

A continuous map which becomes differentiable after composition with a map with injective
differential is differentiable.  So two injective immersions of compact manifolds of one dimension
with the same image differ by a homeomorphism with bijective differentials, and this homeomorphism
respects the interior.

## Main results

* `Manifold.mdifferentiableAt_of_comp_eventuallyEq`: cancellation of a map with injective
  differential, at one point, with the chain rule for the factor.
* `Manifold.isInteriorPoint_of_range_subset`: corresponding points of two injective immersions:
  if the first is interior then so is the second.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {W : Type*} [TopologicalSpace W] [ChartedSpace G W]

/-- A map `Φ`, continuous at `m`, is differentiable at `m` when a map `j'` with injective
differential at `Φ m` composed with it is differentiable at `m`; the differentials then compose. -/
theorem mdifferentiableAt_of_comp_eventuallyEq [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
    {Φ : M → M'} {j' : M' → W} {g : M → W} {m : M} (hΦ : ContinuousAt Φ m)
    (hj' : MDifferentiableAt I' J j' (Φ m)) (hg : MDifferentiableAt I J g m)
    (hd : Injective (mfderiv I' J j' (Φ m))) (h : j' ∘ Φ =ᶠ[𝓝 m] g) :
    MDifferentiableAt I I' Φ m ∧
      ∀ v, (mfderiv I' J j' (Φ m) (mfderiv I I' Φ m v) : F) = (mfderiv I J g m v : F) := by
  obtain ⟨ρ, hρ⟩ := (mfderiv I' J j' (Φ m)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  let ρc : F →L[ℝ] E' := LinearMap.toContinuousLinearMap (ρ : F →ₗ[ℝ] E')
  have hgm : j' (Φ m) = g m := h.self_of_nhds
  set u₀ := extChartAt I m m with hu₀
  set κ := writtenInExtChartAt I I' m Φ with hκ
  let G : E' → E' := fun y => ρc (writtenInExtChartAt I' J (Φ m) j' y)
  have hκ0 : κ u₀ = extChartAt I' (Φ m) (Φ m) := by simp [κ, u₀, writtenInExtChartAt]
  have hG : HasFDerivWithinAt G ((ContinuousLinearEquiv.refl ℝ E' : E' →L[ℝ] E'))
      (range I') (κ u₀) := by
    rw [hκ0]
    refine (ρc.hasFDerivAt.comp_hasFDerivWithinAt _ hj'.hasMFDerivAt.2).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hρ v
  have hsymm : Tendsto (extChartAt I m).symm (𝓝[range I] u₀) (𝓝 m) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) m).le
  have hev : ∀ᶠ u in 𝓝[range I] u₀,
      G (κ u) = ρc (writtenInExtChartAt I J m g u) := by
    filter_upwards [hsymm.eventually h,
      hsymm.eventually (hΦ.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (Φ m)))]
      with u hu hus
    simp only [G, κ, writtenInExtChartAt, comp_apply] at hu ⊢
    rw [(extChartAt I' (Φ m)).left_inv hus, hu, hgm]
  have hB : HasFDerivWithinAt (G ∘ κ) (ρc.comp (mfderiv I J g m)) (range I) u₀ := by
    refine (ρc.hasFDerivAt.comp_hasFDerivWithinAt u₀ hg.hasMFDerivAt.2).congr_of_eventuallyEq
      hev ?_
    simp [G, κ, u₀, writtenInExtChartAt, hgm]
  have hκc : Tendsto κ (𝓝[range I] u₀) (𝓝[range I'] (κ u₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun u => ?_⟩
    · rw [hκ0]
      exact ((continuousAt_extChartAt (Φ m)).comp hΦ).tendsto.comp hsymm
    · rw [hκ]
      simp only [writtenInExtChartAt, comp_apply, extChartAt_coe]
      exact mem_range_self _
  have hder := hasFDerivWithinAt_of_comp_left hκc hG hB
  have hΦd : HasMFDerivAt I I' Φ m
      (((ContinuousLinearEquiv.refl ℝ E').symm : E' →L[ℝ] E').comp
        (ρc.comp (mfderiv I J g m))) := ⟨hΦ, hder⟩
  refine ⟨hΦd.mdifferentiableAt, fun v => ?_⟩
  have h1 := (hj'.hasMFDerivAt.comp m hΦd).mfderiv
  rw [h.mfderiv_eq] at h1
  rw [hΦd.mfderiv]
  exact (congrArg (fun T : E →L[ℝ] F => T v) h1).symm

/-- Let two injective maps with injective differentials, of manifolds of one dimension into one
manifold, the second from a compact manifold, have nested images.  A point of the second manifold
over the image of an interior point of the first is interior. -/
theorem isInteriorPoint_of_range_subset [T2Space W] [CompactSpace M']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [IsManifold I' 1 M']
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {j : M → W} {j' : M' → W}
    (hj : Continuous j) (hj' : Continuous j') (hinj : Injective j')
    (hsub : range j ⊆ range j') {m : M} {m' : M'} (hm : j m = j' m')
    (hdj : MDifferentiableAt I J j m) (hdj' : MDifferentiableAt I' J j' m')
    (hi : Injective (mfderiv I J j m)) (hi' : Injective (mfderiv I' J j' m'))
    (hint : I.IsInteriorPoint m) : I'.IsInteriorPoint m' := by
  choose Φ hΦ using fun x => hsub (mem_range_self x)
  have hΦm : Φ m = m' := hinj ((hΦ m).trans hm)
  have hΦc : Continuous Φ := by
    rw [(hj'.isClosedEmbedding hinj).isEmbedding.continuous_iff,
      show j' ∘ Φ = j from funext hΦ]
    exact hj
  subst hΦm
  obtain ⟨hd, hchain⟩ := mdifferentiableAt_of_comp_eventuallyEq hΦc.continuousAt hdj' hdj hi'
    (Eventually.of_forall hΦ)
  have hdinj : Injective (mfderiv I I' Φ m) := fun v w hvw => hi
    ((hchain v).symm.trans ((congrArg _ hvw).trans (hchain w)))
  refine hd.isInteriorPoint_of_surjective_mfderiv ?_ hint
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I I' Φ m).toLinearMap) hdim).1 hdinj

end Manifold
