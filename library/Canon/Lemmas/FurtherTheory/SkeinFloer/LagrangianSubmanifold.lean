/-
Isotropic subsets of an embedded complex manifold as complex submanifolds.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.SymplecticSubmanifold
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Isotropic submanifolds

Let `M` be a complex manifold embedded in a complex vector space and `C` a subset of it whose image
has isotropic parametrisations.  Then `C` is an isotropic complex submanifold of `M`.

## Main results

* `FurtherTheory.SkeinFloer.exists_parametrised_submanifold`
* `FurtherTheory.SkeinFloer.exists_isotropic_submanifold`
-/

open Set Function Filter Module Manifold Topology FarTopology.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ω M]

omit [FiniteDimensional ℂ V] in
/-- A holomorphic embedding which factors through an embedded manifold is one into it. -/
theorem isSmoothEmbedding_of_comp {L : Type} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℂ, E) ω L] {i : L → M} {j : M → V}
    (hj : IsSmoothEmbedding 𝓘(ℂ, F) 𝓘(ℂ, V) ω j)
    (hji : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω (j ∘ i)) :
    IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, F) ω i := by
  have hi : IsEmbedding i := IsEmbedding.of_comp_iff hj.isEmbedding |>.1 hji.isEmbedding
  have hc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω i := fun x =>
    (ContMDiffAt.iff_comp_isImmersionAt (hj.isImmersion.isImmersionAt (i x))).2
      ⟨hi.continuous.continuousAt, hji.contMDiff x⟩
  refine ⟨isImmersion_of_injective_mfderiv hc fun x => ?_, hi⟩
  have h := hji.isImmersion.injective_mfderiv (by simp) x
  rw [mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    at h
  exact Injective.of_comp h

/-- **Parametrised submanifolds.**  When the image of a subset `C` of `M` has a parametrisation at
each point, then `C` is a complex submanifold of `M`, and the derivatives of the parametrisations
give its tangent spaces. -/
theorem exists_parametrised_submanifold {j : M → V} (hj : IsSmoothEmbedding 𝓘(ℂ, F) 𝓘(ℂ, V) ω j)
    (C : Set M) {χ : C → E → V} (hχ : ∀ x : C, IsParametrisation (j '' C) (j x) (χ x)) :
    ∃ (_ : ChartedSpace E C) (_ : IsManifold 𝓘(ℂ, E) ω C),
      IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω (j ∘ Subtype.val : C → V) ∧
      IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, F) ω (Subtype.val : C → M) ∧
      ∀ (x : C) (u : E), mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) (j ∘ Subtype.val) x u = fderiv ℂ (χ x) 0 u := by
  have hjC : IsEmbedding (j ∘ Subtype.val : C → V) := hj.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range (j ∘ Subtype.val : C → V) = j '' C := by rw [range_comp, Subtype.range_coe]
  choose e he hx h0 heq using fun x : C =>
    exists_mem_immersedCharts hjC (x := x) (χ := χ x) (by rw [hr]; exact hχ x)
  let c : ChartedSpace E C :=
    { atlas := immersedCharts E (j ∘ Subtype.val)
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := he }
  have hM : IsManifold 𝓘(ℂ, E) ω C := isManifold_of_immersedCharts subset_rfl
  have hS : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω (j ∘ Subtype.val : C → V) :=
    isSmoothEmbedding_of_immersedCharts subset_rfl hjC
  refine ⟨c, hM, hS, isSmoothEmbedding_of_comp hj hS, fun x w => ?_⟩
  rw [mfderiv_eq_fderiv_chart (hS.contMDiff.mdifferentiableAt (by simp))]
  have h1 : (j ∘ Subtype.val) ∘ (e x).symm =ᶠ[𝓝 (e x x)] χ x :=
    eventually_of_mem ((e x).open_target.mem_nhds ((e x).map_source (hx x))) (heq x)
  show fderiv ℂ ((j ∘ Subtype.val) ∘ (e x).symm) (e x x) w = _
  rw [h1.fderiv_eq, h0]

/-- **Isotropic submanifolds.**  Let `β` be a field of bilinear forms on the vector space.  When the
image of a subset `C` of `M` has at each point a parametrisation on whose tangent space there `β`
vanishes, then `C` is a complex submanifold of `M` on whose tangent spaces `β` vanishes. -/
theorem exists_isotropic_submanifold {j : M → V} (hj : IsSmoothEmbedding 𝓘(ℂ, F) 𝓘(ℂ, V) ω j)
    (β : V → LinearMap.BilinForm ℂ V) (C : Set M)
    (h : ∀ x : C, ∃ χ : E → V, IsParametrisation (j '' C) (j x) χ ∧
      ∀ u v, pullbackCoeff β χ u v 0 = 0) :
    ∃ (_ : ChartedSpace E C) (_ : IsManifold 𝓘(ℂ, E) ω C),
      IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω (j ∘ Subtype.val : C → V) ∧
      IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, F) ω (Subtype.val : C → M) ∧
      ∀ (x : C) (u v : TangentSpace 𝓘(ℂ, E) x), β (j x)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) (j ∘ Subtype.val) x u)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) (j ∘ Subtype.val) x v) = 0 := by
  choose χ hχ hβ using h
  obtain ⟨c, hM, hS, hS', hd⟩ := exists_parametrised_submanifold hj C hχ
  refine ⟨c, hM, hS, hS', fun x u v => ?_⟩
  refine (congrArg₂ (fun a b : V => β (j x) a b) (hd x u) (hd x v)).trans ?_
  rw [← (hχ x).2.1]
  exact hβ x u v

end FurtherTheory.SkeinFloer

end
