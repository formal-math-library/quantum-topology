/-
Smooth left inverses of immersions near a point.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Smooth left inverses of immersions

An immersion of a finite-dimensional vector space into a manifold has a smooth left inverse near the
image of each of its points.  On a compact set on which the immersion is injective, the left inverse
can be read off on the whole image.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_contMDiffOn_leftInverse`: the left inverse.
* `FurtherNotions.RelativeHandlebody.exists_retraction`: the left inverse on the image of a compact set.
* `FurtherNotions.RelativeHandlebody.not_isLocalMax_comp`: a coordinate of a local diffeomorphism has no
  local maximum.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A coordinate of a map with injective derivative between spaces of equal dimension has no local
maximum. -/
theorem not_isLocalMax_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (h : Module.finrank ℝ V = Module.finrank ℝ W) {θ : V → W} {v : V}
    (hθ : DifferentiableAt ℝ θ v) (hd : Injective (fderiv ℝ θ v)) {l : W →L[ℝ] ℝ} (hl : l ≠ 0) :
    ¬ IsLocalMax (fun w => l (θ w)) v := by
  intro hmax
  have h1 : fderiv ℝ (fun w => l (θ w)) v = l.comp (fderiv ℝ θ v) :=
    (l.hasFDerivAt.comp v hθ.hasFDerivAt).fderiv
  have h2 := h1.symm.trans hmax.fderiv_eq_zero
  have hs : Surjective (fderiv ℝ θ v : V →ₗ[ℝ] W) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hd
  refine hl (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u, rfl⟩ := hs w
  exact DFunLike.congr_fun h2 u

/-- An injective continuous linear map of a finite-dimensional space into a normed space has a
continuous linear left inverse. -/
private theorem exists_continuousLinearMap_leftInverse {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : V →L[ℝ] F) (hD : Injective D) :
    ∃ B : F →L[ℝ] V, ∀ v, B (D v) = v := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.range (D : V →ₗ[ℝ] F))
  set e : V ≃ₗ[ℝ] LinearMap.range (D : V →ₗ[ℝ] F) := LinearEquiv.ofInjective (D : V →ₗ[ℝ] F) hD
  refine ⟨(LinearMap.toContinuousLinearMap e.symm.toLinearMap).comp P, fun v => ?_⟩
  have h1 : P (D v) = e v := hP (e v)
  simp [h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Left inverses of immersions.**  A smooth map of an open set of a finite-dimensional space into
a manifold, with injective differential at a point, has a smooth left inverse near the image of this
point. -/
theorem exists_contMDiffOn_leftInverse {f : V → M} {U : Set V} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, V) I ∞ f U) {v : V} (hv : v ∈ U)
    (hd : Injective (mfderiv 𝓘(ℝ, V) I f v)) :
    ∃ (r : M → V) (O : Set M), IsOpen O ∧ f v ∈ O ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ r O ∧
      ∀ᶠ w in 𝓝 v, r (f w) = w := by
  have hcV : CompleteSpace V := FiniteDimensional.complete ℝ V
  set φ := extChartAt I (f v) with hφ
  have hsrc : f v ∈ φ.source := mem_extChartAt_source (I := I) (f v)
  have hso : IsOpen φ.source := isOpen_extChartAt_source (I := I) (f v)
  have hφs : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  set W : Set V := U ∩ f ⁻¹' φ.source with hW
  have hWo : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU hso
  have hvW : v ∈ W := ⟨hv, hsrc⟩
  have hc : ContDiffOn ℝ ∞ (φ ∘ f) W := contMDiffOn_iff_contDiffOn.1
    (hφs.comp (hf.mono inter_subset_left) fun _ hw => hw.2)
  have hfd : MDifferentiableAt 𝓘(ℝ, V) I f v :=
    (hf.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp v (mdifferentiableAt_extChartAt (I := I)
    (by rwa [hφ, extChartAt_source] at hsrc)) hfd
  rw [mfderiv_eq_fderiv] at hcomp
  have hDinj : Injective (fderiv ℝ (φ ∘ f) v) := by
    rw [hcomp]
    exact (isInvertible_mfderiv_extChartAt (I := I) hsrc).injective.comp hd
  obtain ⟨B, hB⟩ := exists_continuousLinearMap_leftInverse _ hDinj
  set g : V → V := fun w => B (φ (f w)) with hg
  have hgs : ContDiffOn ℝ ∞ g W := B.contDiff.comp_contDiffOn hc
  have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) v := by
    have h1 : HasFDerivAt (φ ∘ f) (fderiv ℝ (φ ∘ f) v) v :=
      ((hc.contDiffAt (hWo.mem_nhds hvW)).differentiableAt (by simp)).hasFDerivAt
    have h2 := B.hasFDerivAt.comp v h1
    have h3 : B.comp (fderiv ℝ (φ ∘ f) v) =
        ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) := by
      ext w
      simp [hB]
    rw [← h3]
    exact h2
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hst := (hgs.contDiffAt (hWo.mem_nhds hvW)).hasStrictFDerivAt' hgd hn
  -- an open set on which `g` is a diffeomorphism
  have hbij : ∀ᶠ w in 𝓝 v, Bijective (fderiv ℝ g w) := by
    have hcont : ContinuousAt (fderiv ℝ g) v :=
      (hgs.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hvW)
    have hmem := (ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V).nhds
    rw [← hgd.fderiv] at hmem
    filter_upwards [hcont.preimage_mem_nhds hmem] with w hw
    obtain ⟨A, hA⟩ := hw
    rw [← hA]
    exact A.bijective
  set P := hst.toOpenPartialHomeomorph g
  have hP : P.source ∈ 𝓝 v := P.open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source
  obtain ⟨G, hGsub, hGo, hvG⟩ := eventually_nhds_iff.1
    (hbij.and (inter_mem hP (hWo.mem_nhds hvW)))
  have hGi : InjOn g G := fun a ha b hb hab => P.injOn (hGsub a ha).2.1 (hGsub b hb).2.1 hab
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hGo
    (hgs.mono fun w hw => (hGsub w hw).2.2) hGi fun w hw => (hGsub w hw).1
  have hBφ : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => B (φ x)) φ.source :=
    B.contMDiff.comp_contMDiffOn hφs
  refine ⟨fun x => invFunOn g G (B (φ x)), φ.source ∩ (fun x => B (φ x)) ⁻¹' (g '' G),
    hBφ.continuousOn.isOpen_inter_preimage hso hopen, ⟨hsrc, mem_image_of_mem g hvG⟩,
    hinv.contMDiffOn.comp (hBφ.mono inter_subset_left) fun _ hx => hx.2, ?_⟩
  filter_upwards [hGo.mem_nhds hvG] with w hw
  have h : g w ∈ g '' G := mem_image_of_mem g hw
  exact hGi (invFunOn_mem h) hw (invFunOn_eq h)

/-- **Left inverses on a compact set.**  An immersion which is injective on a compact set has, near
the image of each point of this set, a smooth left inverse on the image of the set. -/
theorem exists_retraction [T2Space M] {f : V → M} {U K : Set V} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, V) I ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U) (hi : InjOn f K) {v : V}
    (hv : v ∈ K) (hd : Injective (mfderiv 𝓘(ℝ, V) I f v)) :
    ∃ (r : M → V) (O : Set M), IsOpen O ∧ f v ∈ O ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ r O ∧
      ∀ w ∈ K, f w ∈ O → r (f w) = w := by
  obtain ⟨r, O, hO, hvO, hr, hrf⟩ := exists_contMDiffOn_leftInverse hU hf (hKU hv) hd
  obtain ⟨N, hN, hNo, hvN⟩ := eventually_nhds_iff.1 hrf
  have hcl : IsClosed (f '' (K \ N)) :=
    ((hK.diff hNo).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hKU))).isClosed
  refine ⟨r, O \ f '' (K \ N), hO.sdiff hcl, ⟨hvO, ?_⟩, hr.mono sdiff_subset, fun w hw hwO => ?_⟩
  · rintro ⟨w, hw, h⟩
    exact hw.2 (hi hw.1 hv h ▸ hvN)
  · by_contra hcon
    exact hwO.2 ⟨w, ⟨hw, fun h => hcon (hN w h)⟩, rfl⟩

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- If a composite agrees, on a set with unique derivatives, with a map whose differential at a
point is injective, then the derivative of the inner map is injective there. -/
theorem injective_fderiv_of_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → M}
    {g : V → M} {θ : V → W} {v : V} {s : Set V} (hs : UniqueDiffWithinAt ℝ s v) (hvs : v ∈ s)
    (hf : MDifferentiableAt 𝓘(ℝ, W) I f (θ v)) (hθ : DifferentiableAt ℝ θ v)
    (hgd : MDifferentiableAt 𝓘(ℝ, V) I g v) (hg : f ∘ θ =ᶠ[𝓝[s] v] g)
    (hd : Injective (mfderiv 𝓘(ℝ, V) I g v)) : Injective (fderiv ℝ θ v) := by
  have hs' := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs
  rw [← mfderivWithin_eq_mfderiv hs' hgd, ← hg.mfderivWithin_eq (hg.eq_of_nhdsWithin hvs),
    mfderivWithin_eq_mfderiv hs' (hf.comp v hθ.mdifferentiableAt),
    mfderiv_comp v hf hθ.mdifferentiableAt, mfderiv_eq_fderiv] at hd
  exact Injective.of_comp hd

end FurtherNotions.RelativeHandlebody

end
