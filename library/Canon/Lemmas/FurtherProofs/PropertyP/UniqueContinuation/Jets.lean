/-
Unique continuation from an open set for jets of class `L²_1`.
-/
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity

/-!
# Unique continuation for jets

A jet of class `L²_1` which on a connected open set solves `∑ i, γ i (e i u) + B u = 0`, with a
symbol of Dirac type and a smooth potential, and vanishes on an open set that meets it, vanishes
there.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.ae_eq_zero_of_jet`.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [Fintype ι] in
/-- The derivatives along a frame of a smooth function on an open set are continuous there. -/
theorem continuousOn_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u : M → V} (hu : ContMDiffOn I 𝓘(ℝ, V) ∞ u Ω) (i : ι) :
    ContinuousOn (frameDeriv e i u) Ω := fun x hx => by
  obtain ⟨v, hv, hvu⟩ := exists_contMDiff_eventuallyEq (I := I) (f := u) (x := x) (by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hu.contMDiffAt (hΩ.mem_nhds hy))
  have h1 : frameDeriv e i v =ᶠ[𝓝 x] frameDeriv e i u := by
    filter_upwards [hvu.eventuallyEq_nhds] with y hy
    unfold frameDeriv
    rw [hy.mfderiv_eq]
    rfl
  exact ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hv
    (by simp)).continuousAt.congr h1).continuousWithinAt

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [DecidableEq ι] [Nonempty ι]
  {he : IsLocalFrameOn I E ∞ e univ} {γ : ι → V →L[ℝ] W}

/-- **Unique continuation for jets.**  A jet which on a connected open set solves
`∑ i, γ i (e i u) + B u = 0` and vanishes on an open set that meets it vanishes there. -/
theorem IsDiracSymbol.ae_eq_zero_of_jet (hγ : IsDiracSymbol γ) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {B : M → V →L[ℝ] W} (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω)
    {J : ↥(frameSobolevJets V he)}
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0)
    {O : Set M} (hO : IsOpen O) (hne : (Ω ∩ O).Nonempty)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → (J.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω → J.1 x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨u, hu, huJ⟩ := hγ.exists_contMDiffOn_of_jet hΩ hB hJ
  have hd := fun i => continuousOn_frameDeriv he hΩ hu i
  have heq : EqOn (fun x => ∑ i, γ i (frameDeriv e i u x) + B x (u x)) (fun _ => 0) Ω :=
    Measure.eqOn_open_of_ae_eq (μ := frameVolume e)
      ((ae_restrict_iff' hΩ.measurableSet).2 (by
        filter_upwards [hJ, huJ] with x h1 h2 hx
        have h3 := h1 hx
        rwa [h2 hx] at h3)) hΩ
      ((continuousOn_finsetSum _ fun i _ => (γ i).continuous.comp_continuousOn (hd i)).add
        (hB.continuousOn.clm_apply hu.continuousOn)) continuousOn_const
  have hzero : EqOn u (fun _ => 0) (Ω ∩ O) :=
    Measure.eqOn_open_of_ae_eq (μ := frameVolume e)
      ((ae_restrict_iff' (hΩ.inter hO).measurableSet).2 (by
        filter_upwards [h0, huJ] with x h1 h2 hx
        have h3 := h1 hx.2
        rwa [h2 hx.1] at h3)) (hΩ.inter hO) (hu.continuousOn.mono inter_subset_left)
      continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hne
  have huΩ := hγ.eqOn_zero_of_sum_add_eq_zero he hΩ hΩc (hu.of_le (WithTop.coe_le_coe.2 le_top))
    hB.continuousOn heq hx₀.1 (by
      filter_upwards [(hΩ.inter hO).mem_nhds hx₀] with x hx using hzero hx)
  filter_upwards [huJ] with x hx hxΩ
  rw [hx hxΩ]
  exact Prod.ext (huΩ hxΩ) (funext fun i => frameDeriv_eq_zero_of_eqOn hΩ huΩ hxΩ i)

end FurtherProofs.PropertyP
