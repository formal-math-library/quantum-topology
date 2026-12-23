/-
Maps of closed Riemann surfaces with complex linear derivatives.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.InteriorDerivative
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.RiemannSurface.DegreeOne

/-!
# Conformal maps of closed Riemann surfaces

## Main results

* `FurtherProofs.OoguriVafa.isHolomorphic_of_mfderiv_turn`: smooth maps to closed Riemann surfaces
  with complex linear derivatives are holomorphic.
* `FurtherProofs.OoguriVafa.eventually_injective_mvfderiv`: the critical points of a holomorphic
  function that is nowhere locally constant are isolated.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Function Set Topology
open SkeinCount (turn hasMFDerivAt_of_hasDerivAt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The complex coordinate of a chart of a closed surface has complex linear derivatives. -/
theorem mvfderiv_coordinate_turn (hS : (𝓡∂ 2).boundary S = ∅)
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {q : S} (hq : q ∈ c.source) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => toComplex (c p)) q ∧
      ∀ v, mvfderiv (𝓡∂ 2) (fun p => toComplex (c p)) q (turn v) =
        Complex.I * mvfderiv (𝓡∂ 2) (fun p => toComplex (c p)) q v := by
  set c' := chartAt (EuclideanHalfSpace 2) q
  have hqi : q ∈ (𝓡∂ 2).interior S := by
    rw [← ModelWithCorners.compl_boundary, hS]
    exact notMem_empty q
  have hq' := toComplex_mem_insideTarget (chart_mem_atlas _ q) (mem_chart_source _ q) hqi
  have hH : DifferentiableAt ℂ (toComplex ∘ (c ∘ c'.symm) ∘ ofComplex) (toComplex (c' q)) := by
    refine (BorderedRiemannSurface.isHolomorphicInside c' (chart_mem_atlas _ _) c
      hc).differentiableAt (((isOpen_lt continuous_const Complex.continuous_im).inter
        ((c'.symm ≫ₕ c).open_source.preimage continuous_ofComplex)).mem_nhds ⟨hq'.1, hq'.2, ?_⟩)
    rw [ofComplex_toComplex]
    show c'.symm (c' q) ∈ c.source
    rwa [c'.left_inv (mem_chart_source _ q)]
  have h := hasMFDerivAt_of_hasDerivAt (h := fun p => toComplex (c p))
    (continuous_toComplex.continuousAt.comp (c.continuousAt hq)) hH.hasDerivAt
  have ht : ∀ v, SkeinCount.planeEquiv (turn v) = Complex.I * SkeinCount.planeEquiv v := fun v => by
    apply Complex.ext <;> simp [SkeinCount.planeEquiv_apply, turn]
  refine ⟨h.mdifferentiableAt, fun v => ?_⟩
  refine (DFunLike.congr_fun h.mfderiv _).trans (Eq.trans ?_ (congrArg (Complex.I * ·)
    (DFunLike.congr_fun h.mfderiv v)).symm)
  exact (congrArg (_ * ·) (ht v)).trans (mul_left_comm _ _ _)

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- A smooth map to a closed surface with complex linear derivatives is holomorphic. -/
theorem isHolomorphic_of_mfderiv_turn (hT : (𝓡∂ 2).boundary T = ∅) {f : S → T}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (ht : ∀ p (v : EuclideanSpace ℝ (Fin 2)), mfderiv (𝓡∂ 2) (𝓡∂ 2) f p (turn v) =
      turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v : EuclideanSpace ℝ (Fin 2))) :
    BorderedRiemannSurface.IsHolomorphic f := by
  refine ⟨hf.continuous, fun c hc c' hc' z hz => ?_⟩
  obtain ⟨h1, h2⟩ := mvfderiv_coordinate_turn hT hc' hz.2.2
  have h3 := h1.hasMFDerivAt.comp (c.symm (ofComplex z))
    ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (differentiableAt_comp_symm_of_turn hc hz.1 hz.2.1 h3.mdifferentiableAt
    fun v => ?_).differentiableWithinAt
  refine (DFunLike.congr_fun h3.mfderiv (turn v)).trans (Eq.trans ?_ (congrArg (Complex.I * ·)
    (DFunLike.congr_fun h3.mfderiv v)).symm)
  exact (congrArg (mvfderiv (𝓡∂ 2) (fun p => toComplex (c' p)) _) (ht _ v)).trans (h2 _)

/-- A holomorphic function that is not constant near a point is open there, and near the point it
takes the value only there and has no other critical points. -/
theorem eventually_injective_mvfderiv (hS : (𝓡∂ 2).boundary S = ∅) {f : S → ℂ} {N : Set S}
    (hN : IsOpen N) {p : S} (hp : p ∈ N) (hf : ∀ q ∈ N, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f q)
    (hfi : ∀ q ∈ N, ∀ v, mvfderiv (𝓡∂ 2) f q (turn v) = Complex.I * mvfderiv (𝓡∂ 2) f q v)
    (hne : ¬ ∀ᶠ q in 𝓝 p, f q = f p) :
    (∀ᶠ q in 𝓝[≠] p, Injective (mvfderiv (𝓡∂ 2) f q) ∧ f q ≠ f p) ∧ 𝓝 (f p) ≤ map f (𝓝 p) := by
  have hpi : p ∈ (𝓡∂ 2).interior S := by
    rw [← ModelWithCorners.compl_boundary, hS]
    exact notMem_empty p
  set c := chartAt (EuclideanHalfSpace 2) p
  have hz := toComplex_mem_insideTarget (chart_mem_atlas _ p) (mem_chart_source _ p) hpi
  have hzp : insideParam c (toComplex (c p)) = p := insideParam_toComplex (mem_chart_source _ p)
  set z := toComplex (c p)
  let F : ℂ → ℂ := fun w => f (insideParam c w)
  let U : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ c.target ∩ c.symm ⁻¹' N}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.symm.isOpen_inter_preimage hN).preimage continuous_ofComplex)
  have hzU : z ∈ U := ⟨hz.1, hz.2, (congrArg (· ∈ N) hzp).mpr hp⟩
  have hF : DifferentiableOn ℂ F U := fun w hw => (differentiableAt_comp_symm_of_turn
    (chart_mem_atlas _ p) hw.1 hw.2.1 (hf _ hw.2.2) (hfi _ hw.2.2)).differentiableWithinAt
  have hmap : 𝓝 p = map (insideParam c) (𝓝 z) := by rw [map_insideParam_nhds hz, hzp]
  have hneF : ¬ ∀ᶠ w in 𝓝 z, F w = F z := fun h => hne (by
    rw [hmap]
    exact h.mono fun w hw => hw.trans (congrArg f hzp))
  have hFa := hF.analyticAt (hU.mem_nhds hzU)
  refine ⟨?_, ?_⟩
  · have h1 := (RiemannSurface.DegreeOne.eventually_isSimpleAt hU hF.mdifferentiableOn hzU hneF).and
      ((hFa.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hneF)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    rw [hmap]
    refine h1.mono fun w hw hwp => ?_
    obtain ⟨⟨V, hV, hwV, hVU, hi⟩, hwz⟩ := hw fun h => hwp ((congrArg _ h).trans hzp)
    refine ⟨injective_mvfderiv_of_injOn hS (N := insideParam c '' V) (isOpen_iff_mem_nhds.2 ?_)
      (mem_image_of_mem _ hwV) ?_ ?_ ?_, fun h => hwz (h.trans (congrArg f hzp.symm))⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [← map_insideParam_nhds ⟨(hVU hx).1, (hVU hx).2.1⟩]
      exact image_mem_map (hV.mem_nhds hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact hf _ (hVU hx).2.2
    · rintro _ ⟨x, hx, rfl⟩
      exact hfi _ (hVU hx).2.2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      exact congrArg _ (hi hx hy h)
  · have h1 := hFa.eventually_constant_or_nhds_le_map_nhds.resolve_left hneF
    rw [hmap, map_map, ← hzp]
    exact h1

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
