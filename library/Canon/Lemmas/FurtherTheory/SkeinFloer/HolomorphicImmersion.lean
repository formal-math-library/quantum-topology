/-
Holomorphic maps with injective derivative are immersions.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Holomorphic immersions

In suitable holomorphic coordinates of the target a holomorphic map of finite-dimensional complex
manifolds with injective derivative at a point is a linear inclusion near that point.

## Main results

* `FurtherTheory.SkeinFloer.exists_flattening`: the case of open subsets of vector spaces.
* `FurtherTheory.SkeinFloer.isImmersion_of_injective_mfderiv`: the immersion criterion.
-/

open Set Function Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Flattening**: near a point where its derivative is injective, a holomorphic map is the
inclusion of the first factor in suitable holomorphic coordinates of the target. -/
theorem exists_flattening (hdim : finrank ℂ E + finrank ℂ F = finrank ℂ V) {χ : E → V} {a : E}
    (hχ : AnalyticAt ℂ χ a) (hA : Injective (fderiv ℂ χ a)) :
    ∃ Θ : OpenPartialHomeomorph V (E × F), (a, 0) ∈ Θ.target ∧ ContDiffOn ℂ ω Θ Θ.source ∧
      ContDiffOn ℂ ω Θ.symm Θ.target ∧ ∀ z, Θ.symm (z, 0) = χ z := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  set A : E →L[ℂ] V := fderiv ℂ χ a with hAdef
  -- a complement of the range of the derivative, identified with `F`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range (A : E →ₗ[ℂ] V))
  have hqF : finrank ℂ F = finrank ℂ q := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj hA] at h1
    omega
  let e : F ≃ₗ[ℂ] q := LinearEquiv.ofFinrankEq F q hqF
  let B : F →L[ℂ] V := LinearMap.toContinuousLinearMap (q.subtype ∘ₗ e.toLinearMap)
  let L : (E × F) ≃L[ℂ] V :=
    (LinearEquiv.ofBijective ((A : E →ₗ[ℂ] V).coprod (B : F →ₗ[ℂ] V)) (by
      have hinj : Injective ((A : E →ₗ[ℂ] V).coprod (B : F →ₗ[ℂ] V)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨u, w⟩ huw
        have h0 : A u + (e w : V) = 0 := huw
        have h1 : (e w : V) ∈ LinearMap.range (A : E →ₗ[ℂ] V) :=
          ⟨-u, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
        have h2 : (e w : V) = 0 := (Submodule.disjoint_def.1 hq.disjoint) _ h1 (e w).2
        have h3 : w = 0 := e.map_eq_zero_iff.1 (Subtype.ext h2)
        rw [h2, add_zero] at h0
        exact Prod.ext (hA (h0.trans (map_zero A).symm)) h3
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_prod, hdim])).1 hinj⟩)).toContinuousLinearEquiv
  let G : E × F → V := fun p => χ p.1 + B p.2
  -- an open set of good parameters
  obtain ⟨U, hU, hUo, haU⟩ := mem_nhds_iff.1 hχ.eventually_analyticAt
  have hUF : IsOpen (U ×ˢ (univ : Set F)) := hUo.prod isOpen_univ
  have hG : ContDiffOn ℂ ω G (U ×ˢ (univ : Set F)) := fun p hp =>
    (((AnalyticAt.contDiffAt (hU hp.1)).comp p contDiffAt_fst).add
      (B.contDiff.contDiffAt.comp p contDiffAt_snd)).contDiffWithinAt
  have ha : (a, (0 : F)) ∈ U ×ˢ (univ : Set F) := ⟨haU, mem_univ _⟩
  have hGa : ContDiffAt ℂ ω G (a, 0) := hG.contDiffAt (hUF.mem_nhds ha)
  have hGd : HasFDerivAt G (L : (E × F) →L[ℂ] V) (a, 0) :=
    ((hχ.differentiableAt.hasFDerivAt (x := (a, (0 : F)).1)).comp (a, (0 : F))
      hasFDerivAt_fst).add (B.hasFDerivAt.comp (a, (0 : F)) hasFDerivAt_snd)
  let Γ₀ : OpenPartialHomeomorph (E × F) V := hGa.toOpenPartialHomeomorph G hGd (by simp)
  let W : Set (E × F) := Γ₀.source ∩ ((U ×ˢ (univ : Set F)) ∩
    (fderiv ℂ G) ⁻¹' range ((↑) : ((E × F) ≃L[ℂ] V) → (E × F) →L[ℂ] V))
  have hW : IsOpen W := Γ₀.open_source.inter
    ((hG.continuousOn_fderiv_of_isOpen hUF (by simp)).isOpen_inter_preimage hUF
      ContinuousLinearEquiv.isOpen)
  have haW : (a, (0 : F)) ∈ W :=
    ⟨hGa.mem_toOpenPartialHomeomorph_source hGd (by simp), ha, L, hGd.fderiv.symm⟩
  let Γ : OpenPartialHomeomorph (E × F) V := Γ₀.restrOpen W hW
  have hΓ : Γ.source = W := inter_eq_right.2 inter_subset_left
  refine ⟨Γ.symm, (hΓ.symm ▸ haW : (a, (0 : F)) ∈ Γ.source), fun v hv => ?_, fun p hp => ?_,
    fun z => ?_⟩
  · have hv' : Γ.symm v ∈ W := hΓ ▸ Γ.map_target hv
    obtain ⟨f', hf'⟩ := hv'.2.2
    have hd := hG.contDiffAt (hUF.mem_nhds hv'.2.1)
    exact (Γ.contDiffAt_symm hv (f₀' := f')
      (hf' ▸ (hd.differentiableAt (by simp)).hasFDerivAt) hd).contDiffWithinAt
  · have hp' : p ∈ W := hΓ ▸ hp
    exact (hG.contDiffAt (hUF.mem_nhds hp'.2.1)).contDiffWithinAt
  · show χ z + B 0 = χ z
    rw [map_zero, add_zero]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℂ, V) ω N]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ω M]
  [IsManifold 𝓘(ℂ, V) ω N] in
/-- The differential of a map is its derivative read in the charts at the point and its image. -/
theorem mfderiv_eq_fderiv_chart {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, V) f x) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) f x =
      fderiv ℂ ((chartAt V (f x)) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  rw [h.mfderiv]
  simp [writtenInExtChartAt]
  rfl

/-- **Immersion criterion at a point**, with a prescribed complement. -/
theorem isImmersionAtOfComplement_of_injective_mfderiv
    (hdim : finrank ℂ E + finrank ℂ F = finrank ℂ V) {f : M → N} {x : M}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω f)
    (hinj : Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) f x)) :
    IsImmersionAtOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, V) ω f x := by
  set φ₀ := chartAt E x with hφ₀
  set ψ₀ := chartAt V (f x) with hψ₀
  have hx : φ₀.symm (φ₀ x) = x := φ₀.left_inv (mem_chart_source E x)
  let g : E → V := ψ₀ ∘ f ∘ φ₀.symm
  have hU : IsOpen (φ₀.target ∩ φ₀.symm ⁻¹' (f ⁻¹' ψ₀.source)) :=
    φ₀.isOpen_inter_preimage_symm (ψ₀.open_source.preimage hf.continuous)
  have hxU : φ₀ x ∈ φ₀.target ∩ φ₀.symm ⁻¹' (f ⁻¹' ψ₀.source) :=
    ⟨φ₀.map_source (mem_chart_source E x), by
      show f (φ₀.symm (φ₀ x)) ∈ ψ₀.source
      rw [hx]; exact mem_chart_source V (f x)⟩
  have hg : AnalyticAt ℂ g (φ₀ x) := by
    have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, V) ω g (φ₀.target ∩ φ₀.symm ⁻¹' (f ⁻¹' ψ₀.source)) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, V)) (x := f x)).comp
        (hf.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).mono
          inter_subset_left)) fun y hy => hy.2
    exact ((contMDiffOn_iff_contDiffOn.1 h).contDiffAt (hU.mem_nhds hxU)).analyticAt
  have hginj : Injective (fderiv ℂ g (φ₀ x)) := by
    rw [mfderiv_eq_fderiv_chart (hf.mdifferentiableAt (by simp))] at hinj
    exact hinj
  obtain ⟨Θ, haΘ, hΘ, hΘs, hχ⟩ := exists_flattening hdim hg hginj
  let L : (E × F) ≃L[ℂ] V := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, hdim])
  -- the domain on which everything is in normal form
  let s : Set M := φ₀.source ∩ φ₀ ⁻¹' ((fun z => (z, (0 : F))) ⁻¹' Θ.target)
  have hs : IsOpen s := φ₀.isOpen_inter_preimage (Θ.open_target.preimage (by fun_prop))
  let φ : OpenPartialHomeomorph M E := φ₀.restr s
  let ψ : OpenPartialHomeomorph N V :=
    ψ₀.trans (Θ.trans L.toHomeomorph.toOpenPartialHomeomorph)
  have hgx : Θ.symm (φ₀ x, 0) = ψ₀ (f x) := by
    rw [hχ]
    exact congrArg (fun y => ψ₀ (f y)) hx
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt L φ ψ ?_ ?_ ?_ ?_ ?_
  · rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source E x, mem_chart_source E x, haΘ⟩
  · exact ⟨mem_chart_source V (f x), hgx ▸ Θ.map_target haΘ, mem_univ _⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, E))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ω) x) hs
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_iff_contDiffOn.2 (L.contDiff.comp_contDiffOn hΘ)).comp
        ((contMDiffOn_chart (I := 𝓘(ℂ, V)) (x := f x)).mono fun y hy => hy.1) fun y hy => hy.2.1
    · exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, V)) (x := f x)).comp
        (contMDiffOn_iff_contDiffOn.2 (hΘs.comp L.symm.contDiff.contDiffOn fun v hv => hv.1.2))
        fun v hv => hv.2
  · intro u hu
    have hu' : u ∈ φ₀.target ∧ φ₀.symm u ∈ s := by
      have h : u ∈ φ.target := by simpa using hu
      rw [OpenPartialHomeomorph.restr_target, hs.interior_eq] at h
      exact h
    have hΘu : (u, (0 : F)) ∈ Θ.target := by
      have h := hu'.2.2
      rw [mem_preimage, φ₀.right_inv hu'.1] at h
      exact h
    show L (Θ (g u)) = L (u, 0)
    rw [← hχ, Θ.right_inv hΘu]

/-- **Immersion criterion**: a holomorphic map with injective differentials is an immersion. -/
theorem isImmersion_of_injective_mfderiv {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) f x)) :
    IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, V) ω f := by
  obtain hM | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
  · exact IsImmersionOfComplement.isImmersion (F := Unit) isEmptyElim
  have hle : finrank ℂ E ≤ finrank ℂ V := LinearMap.finrank_le_finrank_of_injective
    (f := (show E →L[ℂ] V from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) f x₀).toLinearMap) (hinj x₀)
  have hdim : finrank ℂ E + finrank ℂ (Fin (finrank ℂ V - finrank ℂ E) → ℂ) = finrank ℂ V := by
    rw [finrank_fin_fun]
    omega
  exact IsImmersionOfComplement.isImmersion fun x =>
    isImmersionAtOfComplement_of_injective_mfderiv hdim hf (hinj x)

end FurtherTheory.SkeinFloer

end
