/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceCharts
import Canon.Lemmas.Surface.IdealRealization.Separated
import Canon.Lemmas.Surface.IdealRealization.Unglue
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# Half-plane charts of the faces and of the triangle

The half-plane charts of the faces of a triangulated surface can be chosen so that they lift to
half-plane charts of the model triangle.

## Main statement

* `FurtherTheorems.SLnInjective.exists_isFaceCharts_lift`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Surface Surface.IdealRealization

noncomputable section

namespace FurtherTheorems.SLnInjective

section Cancel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- A continuous map whose composite with an immersion is smooth is smooth. -/
theorem contMDiff_of_comp_left {Φ : M' → N} {u : M → M'} (hΦ : ContMDiff I' J ∞ Φ)
    (hd : ∀ y, Function.Injective (mfderiv I' J Φ y)) (hu : Continuous u)
    (hg : ContMDiff I J ∞ (Φ ∘ u)) : ContMDiff I I' ∞ u := by
  intro x
  let b : SmoothBumpFunction J (Φ (u x)) := Classical.arbitrary _
  have hc : ContMDiff J 𝓘(ℝ, V) ∞ fun z => b z • extChartAt J (Φ (u x)) z :=
    b.contMDiff_smul contMDiffOn_extChartAt
  refine Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv (hc.comp hΦ) (hc.comp hg) hu
    (fun _ => rfl) ?_
  have h1 : (fun z => b z • extChartAt J (Φ (u x)) z) =ᶠ[𝓝 (Φ (u x))] extChartAt J (Φ (u x)) := by
    filter_upwards [b.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_smul]
  rw [mfderiv_comp _ (hc.mdifferentiable (by simp) _) (hΦ.mdifferentiable (by simp) _),
    h1.mfderiv_eq]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp (hd (u x))

end Cancel

variable {S D : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S}

/-- **Half-plane charts of the faces which lift to the model triangle.** -/
theorem exists_isFaceCharts_lift (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) :
    ∃ (κ : F → EuclideanSpace ℝ (Fin 2) → S) (κ' : F → EuclideanSpace ℝ (Fin 2) → D),
      IsFaceCharts o lam κ ∧ (∀ f, IsFaceCharts o' τ fun _ => κ' f) ∧
      ∀ f p, (0 < p 0 ∨ p 0 = 0 ∧ ∃ k, |p 1 - portPlace k| < 1 / 2) → χ f (κ' f p) = κ f p := by
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  have hs' : Fact (SideLeTwo τ.side) := ⟨τ.side_le_two⟩
  have := lam.finite_faces
  obtain ⟨Θ, hΘo, hΘ⟩ := h.exists_diffeomorph_idealRealization_faceMap
  choose η hη hηfix using hΘ
  obtain ⟨ε, G, hε, hε', hGo, hGs, hG⟩ := exists_faceModel
  let T := IdealTriangulation.ofSide lam.side lam.side_surjective hs.out
  let T' := IdealTriangulation.ofSide τ.side τ.side_surjective hs'.out
  have hT : T.IsSmooth (𝓡∂ 2) orientation := IdealTriangulation.isSmooth_ofSide _
  have hT' : T'.IsSmooth (𝓡∂ 2) orientation := IdealTriangulation.isSmooth_ofSide _
  obtain ⟨χ₀, hχ₀⟩ := T.exists_isFaceMapFamily T'
  have := IdealRealization.t2Space hs.out
  have hS : T2Space S := lam.toHomeomorph.t2Space
  -- the triangle, mapped to the model triangle as the face `f` is mapped to the surface
  let e := (IdealTriangulation.isHomeomorph_faceMap_unit T').homeomorph (T'.faceMap ())
  let u : F → IdealRealization τ.side → D := fun f d => τ.faceMap () (η f (e.symm d))
  have hu : ∀ f x, u f (mk τ.side () x) = τ.faceMap () (η f x) := fun f x =>
    congrArg (fun y => τ.faceMap () (η f y)) (e.symm_apply_apply x)
  have huc : ∀ f, Continuous (u f) := fun f =>
    (τ.continuous_faceMap ()).comp ((η f).continuous.comp e.symm.continuous)
  have hcomp : ∀ f, χ f ∘ u f = Θ ∘ χ₀ f := fun f => by
    funext d
    obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit T').surjective d
    show χ f (u f (mk τ.side () x)) = Θ (χ₀ f (T'.faceMap () x))
    rw [hu, hχ, hχ₀]
    exact (hη f x).symm
  have hus : ∀ f, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (u f) := fun f =>
    contMDiff_of_comp_left (hχ.contMDiff hτ h f) (fun y => by
      obtain ⟨A, hA, -⟩ := hχ.preserves hτ h f y
      exact fun v w hvw => A.injective ((hA v).trans (hvw.trans (hA w).symm))) (huc f)
      (hcomp f ▸ Θ.contMDiff.comp (hχ₀.contMDiff hT' hT f))
  have huo : ∀ f, (orientation (side := τ.side)).Preserves o' (u f) := fun f x => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (hχ.preserves hτ h f _) ?_
      ((hχ.contMDiff hτ h f).mdifferentiable (by simp) _) ((hus f).mdifferentiable (by simp) _)
    rw [hcomp f]
    exact (hΘo _).comp (hχ₀.preserves hT' hT f x) (Θ.mdifferentiable (by simp) _)
      ((hχ₀.contMDiff hT' hT f).mdifferentiable (by simp) _)
  refine ⟨fun f p => Θ (modelChart lam.side ε G f p), fun f p => u f (modelChart τ.side ε G () p),
    isFaceCharts_modelChart Θ.contMDiff hΘo hη hηfix hε hε' hGo hGs hG, fun f =>
      isFaceCharts_modelChart (η := fun _ => η f) (hus f) (huo f) (fun _ => hu f)
        (fun _ => hηfix f) hε hε' hGo hGs hG, fun f p hp => ?_⟩
  have hmk : ∀ z ∈ idealTriangle, χ₀ f (mkOfPlane τ.side () z) = mkOfPlane lam.side f z :=
    fun z hz => by
      rw [mkOfPlane_of_mem _ hz, mkOfPlane_of_mem _ hz]
      exact hχ₀ f _
  refine (congrFun (hcomp f) _).trans (congrArg Θ ?_)
  rcases hp with hp | ⟨h0, k, hk⟩
  · rw [modelChart_of_pos _ hε hε' hG _ hp, modelChart_of_pos _ hε hε' hG _ hp]
    refine hmk _ (sidePoint_mem_of_faceRegion (ofHalf_mem ?_)).1
    rwa [← sign_eq_one_iff, hGs, sign_eq_one_iff]
  · have hw : p ∈ window k := fun i => by
      fin_cases i
      · simp [h0]
      · simpa using hk
    rw [modelChart_of_mem_of_nonneg _ hε _ hw h0.ge, modelChart_of_mem_of_nonneg _ hε _ hw h0.ge]
    exact hmk _ (sidePoint_mem_idealTriangle (middle_add_mem (abs_smul_sub_le hε hε' hw))
      (by simp [h0]) k).1

end FurtherTheorems.SLnInjective
