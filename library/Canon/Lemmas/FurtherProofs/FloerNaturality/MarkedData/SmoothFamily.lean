/-
Smoothly dependent complex structures form smooth families of surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.FamilyStructures

/-!
# Smoothly dependent complex structures

Fields of endomorphisms that depend smoothly on a parameter, read in one vector space, are a smooth
family of linear maps.  Hence surfaces whose complex structures depend smoothly on the parameter are
a smooth family of surfaces, the form in which the continuation of nearly symmetric paths needs
them.

## Main results

* `FloerAnalysis.DependsSmoothly.exists_contDiffOn`: the family of linear maps.
* `FloerAnalysis.DependsSmoothly.comp_param`: changes of the parameter.
* `FurtherProofs.FloerNaturality.isSurfaceFamily_of_dependsSmoothly`: the family of surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

/-- Smooth dependence over a vector space, read as a smooth family of linear maps. -/
theorem FloerAnalysis.DependsSmoothly.exists_contDiffOn {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)] [∀ p, NormedSpace ℝ (E' p)]
    [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)] {F : ∀ p, E → Y p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {T : Set P} {B : Set E} (h : DependsSmoothly (E := E) (E' := E') F N T B) :
    ∃ K : P → E → E →L[ℝ] E, ContDiffOn ℝ ∞ (fun x : P × E => K x.1 x.2) (T ×ˢ B) ∧
      ∀ p ∈ T, ∀ z ∈ B, ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z (K p z v) =
        N p (F p z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z v) := by
  obtain ⟨K, hK, hKs⟩ := h
  refine ⟨K, contDiffOn_clm_apply.2 fun v => ?_, hK⟩
  have h1 : ContMDiff 𝓘(ℝ, P × E) (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) ∞
      fun x : P × E => (x.1, (⟨x.2, v⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    refine contDiff_fst.contMDiff.prodMk ?_
    have h2 : ContMDiff 𝓘(ℝ, P × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ fun x : P × E => (x.2, v) :=
      contDiff_snd.contMDiff.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at h2
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))).comp h2
  have h2 := hKs.comp h1.contMDiffOn (s := T ×ˢ B) fun x hx => hx
  exact ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn h2).contDiffOn

/-- Smooth dependence is kept by smooth changes of the parameter. -/
theorem FloerAnalysis.DependsSmoothly.comp_param {P P' E Z : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
    {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)] [∀ p, NormedSpace ℝ (E' p)]
    [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)] {F : ∀ p, Z → Y p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {T : Set P} {A : Set Z} (h : DependsSmoothly (E := E) (E' := E') F N T A) {T' : Set P'}
    {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) (hT : MapsTo φ T' T) :
    DependsSmoothly (E := E) (E' := fun p => E' (φ p)) (fun p => F (φ p)) (fun p => N (φ p))
      T' A := by
  obtain ⟨K, hK, hKs⟩ := h
  refine ⟨fun p => K (φ p), fun p hp => hK (φ p) (hT hp), ?_⟩
  exact hKs.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun q hq => ⟨hT hq.1, hq.2⟩

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
  {B : Set P} {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- Surfaces whose complex structures depend smoothly on the parameter form a smooth family. -/
theorem isSurfaceFamily_of_dependsSmoothly
    (hdet : ∀ b ∈ B, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p : ℂ →L[ℝ] ℂ).det)
    (hs : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := R) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) B univ) : IsSurfaceFamily B h where
  det_pos := hdet
  exists_structure p₀ := by
    obtain ⟨K, hK, hKI⟩ := (hs.comp (m := (chartAt ℂ p₀).symm) (A₁ := (chartAt ℂ p₀).target)
      (mapsTo_univ _ _) (fun z hz => isLocalDiffeomorphAt_chartAt_symm p₀ hz)
      fun p _ z _ => (h p).mdifferentiable (by simp) z).exists_contDiffOn
    exact ⟨fun x => K x.1 x.2 1, hK.clm_apply contDiffOn_const,
      fun b hb z hz => hKI b hb z hz 1⟩

end FurtherProofs.FloerNaturality
