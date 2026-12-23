/-
Circles and maps of the closed surface drawn back to the surface of a stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.MoveIsotopy
import Canon.Bridge.Proofs.Sutured.Nice.Swept.DiagramIsotopy
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Drawing back to the surface of a stage

The inclusion of the surface of a stage in the closed surface is an open embedding with bijective
real differentials, so smooth circles and smooth maps of plane sets into the open part are drawn
back, and smooth circles are pushed forward.

## Main results

* `FarFloer.Sutured.isSmoothEmbedding_fine`: the circles of a stage in the closed surface.
* `FarFloer.Sutured.exists_pullback_circle`, `FarFloer.Sutured.exists_pullback_map`: drawing
  back.
-/

noncomputable section

open Set Function Topology
open Sutured Sutured.Nice
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)

/-- The inclusion of a stage has bijective differentials over the reals. -/
theorem bijective_mfderiv_inclusion (x : s.diagram.Surface) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.inclusion x) := by
  have hi := injective_mfderiv_real_of_isLocalDiffeomorph s.isLocalDiffeomorph x
  exact ⟨hi, (LinearMap.injective_iff_surjective (f :=
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.inclusion x).toLinearMap)).1 hi⟩

/-- The circles of a stage are smoothly embedded in the closed surface. -/
theorem isSmoothEmbedding_fine (c : Bool) (i : Fin s.diagram.size) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (s.fine.curve c (Fin.castAdd F.num i)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ s.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : T2Space s.diagram.Surface := s.isOpenEmbedding_inclusion.isEmbedding.t2Space
  have he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (family s.diagram c i) := by
    cases c
    exacts [s.diagram.lower_isSmoothEmbedding i, s.diagram.upper_isSmoothEmbedding i]
  obtain ⟨hsm, hinj, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 he
  rw [show s.fine.curve c (Fin.castAdd F.num i) = s.inclusion ∘ family s.diagram c i from
    funext (s.fine_family c i)]
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨s.contMDiff_inclusion.comp hsm, s.injective.comp hinj, fun u => ?_⟩
  rw [mfderiv_comp u (s.contMDiff_inclusion.mdifferentiable (by simp) _)
    (hsm.mdifferentiable (by simp) u)]
  exact (bijective_mfderiv_inclusion s _).1.comp (hd u)

/-- The inverse of the inclusion is smooth on the surface. -/
theorem contMDiffOn_invFun_inclusion [Nonempty s.diagram.Surface] :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFun s.inclusion) F.surface := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ s.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  rw [← s.range_inclusion]
  exact Manifold.contMDiffOn_invFun_of_isOpenEmbedding s.isOpenEmbedding_inclusion
    s.contMDiff_inclusion (bijective_mfderiv_inclusion s)

/-- The inclusion undoes its inverse on the surface. -/
theorem inclusion_invFun [Nonempty s.diagram.Surface] {q : F.Closed} (hq : q ∈ F.surface) :
    s.inclusion (invFun s.inclusion q) = q :=
  invFun_eq (show q ∈ range s.inclusion from s.range_inclusion.symm ▸ hq)

/-- The differential of what the inclusion carries to a map with injective differential is
injective. -/
theorem injective_mfderiv_of_inclusion_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → F.Closed} {g : X → s.diagram.Surface} {x : X}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hev : s.inclusion ∘ g =ᶠ[𝓝 x] f)
    (hd : Injective (mfderiv I 𝓘(ℝ, ℂ) f x)) : Injective (mfderiv I 𝓘(ℝ, ℂ) g x) := by
  have h := mfderiv_comp x (s.contMDiff_inclusion.mdifferentiable (by simp) (g x)) hg
  rw [hev.mfderiv_eq] at h
  intro v w hvw
  refine hd ?_
  rw [h]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.inclusion (g x)) hvw

/-- A smooth circle in the surface is drawn back. -/
theorem exists_pullback_circle {f : Circle → F.Closed}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hsub : range f ⊆ F.surface) :
    ∃ g : Circle → s.diagram.Surface,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ u, s.inclusion (g u) = f u := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ s.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : T2Space s.diagram.Surface := s.isOpenEmbedding_inclusion.isEmbedding.t2Space
  obtain ⟨x₀, -⟩ : f 1 ∈ range s.inclusion := s.range_inclusion.symm ▸ hsub (mem_range_self 1)
  have : Nonempty s.diagram.Surface := ⟨x₀⟩
  have hι : ∀ u, s.inclusion (invFun s.inclusion (f u)) = f u := fun u =>
    inclusion_invFun s (hsub (mem_range_self u))
  obtain ⟨hsm, hinj, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hf
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (invFun s.inclusion ∘ f) :=
    (contMDiffOn_invFun_inclusion s).comp_contMDiff hsm fun u => hsub (mem_range_self u)
  refine ⟨invFun s.inclusion ∘ f, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hg, fun u v huv => hinj ?_, fun u => ?_⟩, hι⟩
  · rw [← hι u, ← hι v]
    exact congrArg s.inclusion huv
  · exact injective_mfderiv_of_inclusion_comp s (hg.mdifferentiable (by simp) u)
      (Filter.Eventually.of_forall hι) (hd u)

/-- A smooth map of an open plane set is drawn back near a set that it sends into the surface. -/
theorem exists_pullback_map {U K : Set ℂ} {P : ℂ → F.Closed} (hU : IsOpen U) (hKU : K ⊆ U)
    (hinj : InjOn P U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) (hK : P '' K ⊆ F.surface)
    [Nonempty s.diagram.Surface] :
    ∃ (U' : Set ℂ) (P' : ℂ → s.diagram.Surface), IsOpen U' ∧ K ⊆ U' ∧ InjOn P' U' ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P' U' ∧
      (∀ ζ ∈ U', Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' ζ)) ∧
      ∀ T ⊆ U', s.inclusion '' (P' '' T) = P '' T := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ s.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hU' : IsOpen (U ∩ P ⁻¹' F.surface) :=
    hP.continuousOn.isOpen_inter_preimage hU F.isOpen_surface
  have hι : ∀ ζ ∈ U ∩ P ⁻¹' F.surface, s.inclusion (invFun s.inclusion (P ζ)) = P ζ :=
    fun ζ hζ => inclusion_invFun s hζ.2
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFun s.inclusion ∘ P) (U ∩ P ⁻¹' F.surface) :=
    (contMDiffOn_invFun_inclusion s).comp (hP.mono inter_subset_left) fun ζ hζ => hζ.2
  refine ⟨_, invFun s.inclusion ∘ P, hU', fun ζ hζ => ⟨hKU hζ, hK (mem_image_of_mem P hζ)⟩,
    fun a ha b hb hab => hinj ha.1 hb.1 ?_, hg, fun ζ hζ => ?_, fun T hT => ?_⟩
  · rw [← hι a ha, ← hι b hb]
    exact congrArg s.inclusion hab
  · exact injective_mfderiv_of_inclusion_comp s
      ((hg.contMDiffAt (hU'.mem_nhds hζ)).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (hU'.mem_nhds hζ) hι) (hPd ζ hζ.1)
  · rw [← image_comp]
    exact image_congr fun ζ hζ => hι ζ (hT hζ)

end FarFloer.Sutured

end
