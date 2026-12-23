/-
Weak solutions of systems of first order with constant symbol on framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet

/-!
# Weak solutions of systems of first order

The equation `∑ k, γ k (e k f) = h`, with constant linear maps `γ k`, has a weak form in which all
derivatives fall on a test function.  It passes to limits in the mean of order one on compact sets.

## Main definition

* `FurtherProofs.PropertyP.IsWeakSolution he γ f h`: the weak form.

## Main results

* `FurtherProofs.PropertyP.isWeakSolution_of_contMDiff`: smooth functions.
* `FurtherProofs.PropertyP.isWeakSolution_of_convergesLocally`: limits.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The function `f` solves the equation `∑ k, γ k (e k f) = h` in the weak sense. -/
def IsWeakSolution (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W) (f : M → V)
    (h : M → W) : Prop :=
  ∀ ψ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ ψ → HasCompactSupport ψ →
    ∫ x, ⟪h x, ψ x⟫ ∂frameVolume e = -∫ x, ∑ k, ⟪γ k (f x),
      frameDeriv e k ψ x + frameDivergence he k x • ψ x⟫ ∂frameVolume e

/-- The functional of a test function on the values of weak solutions. -/
def testFunctional (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W) (ψ : M → W) (x : M) :
    V →L[ℝ] ℝ :=
  ∑ k, (innerSL ℝ (frameDeriv e k ψ x + frameDivergence he k x • ψ x)).comp (γ k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem testFunctional_apply (γ : ι → V →L[ℝ] W) (ψ : M → W) (x : M) (v : V) :
    testFunctional he γ ψ x v =
      ∑ k, ⟪γ k v, frameDeriv e k ψ x + frameDivergence he k x • ψ x⟫ := by
  simp only [testFunctional, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm]

theorem isWeakSolution_iff {γ : ι → V →L[ℝ] W} {f : M → V} {h : M → W} :
    IsWeakSolution he γ f h ↔ ∀ ψ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ ψ → HasCompactSupport ψ →
      ∫ x, innerSL ℝ (ψ x) (h x) ∂frameVolume e =
        -∫ x, testFunctional he γ ψ x (f x) ∂frameVolume e := by
  simp only [IsWeakSolution, testFunctional_apply, innerSL_apply_apply, real_inner_comm]

variable [BoundarylessManifold I M]

omit [MeasurableSpace M] [BorelSpace M] in
theorem continuous_testFunctional (γ : ι → V →L[ℝ] W) {ψ : M → W}
    (hψ : ContMDiff I 𝓘(ℝ, W) ∞ ψ) : Continuous (testFunctional he γ ψ) :=
  continuous_finsetSum _ fun k _ => ((innerSL ℝ).continuous.comp
    ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hψ
      (by simp)).add ((continuous_frameDivergence he k).smul hψ.continuous))).clm_comp
        continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
theorem hasCompactSupport_testFunctional [T2Space M] (γ : ι → V →L[ℝ] W) {ψ : M → W}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (testFunctional he γ ψ) :=
  HasCompactSupport.intro hψ fun x hx => Finset.sum_eq_zero fun k _ => by
    rw [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e k hx,
      smul_zero, add_zero, map_zero, ContinuousLinearMap.zero_comp]

omit [BoundarylessManifold I M] in
/-- Functions which agree almost everywhere. -/
theorem IsWeakSolution.congr {γ : ι → V →L[ℝ] W} {f f' : M → V} {h h' : M → W}
    (hf : IsWeakSolution he γ f h) (hff' : f =ᵐ[frameVolume e] f')
    (hhh' : h =ᵐ[frameVolume e] h') : IsWeakSolution he γ f' h' := fun ψ hψ hc => by
  refine Eq.trans (integral_congr_ae ?_) ((hf ψ hψ hc).trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [hhh'] with x hx
    rw [hx]
  · filter_upwards [hff'] with x hx
    rw [hx]

variable [T2Space M]

/-- **Weak solutions pass to limits** in the mean on compact sets. -/
theorem isWeakSolution_of_convergesLocally {γ : ι → V →L[ℝ] W} {F : ℕ → M → V} {f : M → V}
    {K : ℕ → M → W} {h : M → W} (hFK : ∀ n, IsWeakSolution he γ (F n) (K n))
    (hF : ConvergesLocally 1 (frameVolume e) F f) (hK : ConvergesLocally 1 (frameVolume e) K h) :
    IsWeakSolution he γ f h := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  have h1 := (hK.tendsto_integral (L := fun x => innerSL ℝ (ψ x))
    ((innerSL ℝ).continuous.comp hψ.continuous) (hc.comp_left (map_zero _))).2.2
  have h2 := (hF.tendsto_integral (continuous_testFunctional (he := he) γ hψ)
    (hasCompactSupport_testFunctional γ hc)).2.2
  exact tendsto_nhds_unique h1
    (h2.neg.congr fun n => (isWeakSolution_iff.1 (hFK n) ψ hψ hc).symm)

/-- The difference of two weak solutions. -/
theorem IsWeakSolution.sub {γ : ι → V →L[ℝ] W} {f f' : M → V} {h h' : M → W}
    (hfh : IsWeakSolution he γ f h) (hfh' : IsWeakSolution he γ f' h')
    (hf : ConvergesLocally 1 (frameVolume e) (fun _ => f) f)
    (hf' : ConvergesLocally 1 (frameVolume e) (fun _ => f') f')
    (hh : ConvergesLocally 1 (frameVolume e) (fun _ => h) h)
    (hh' : ConvergesLocally 1 (frameVolume e) (fun _ => h') h') :
    IsWeakSolution he γ (fun x => f x - f' x) fun x => h x - h' x := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  have h1 := continuous_testFunctional (he := he) γ hψ
  have h2 := hasCompactSupport_testFunctional (he := he) γ hc
  have h3 : Continuous fun x => innerSL ℝ (ψ x) := (innerSL ℝ).continuous.comp hψ.continuous
  have h4 : HasCompactSupport fun x => innerSL ℝ (ψ x) := hc.comp_left (map_zero _)
  simp only [map_sub]
  rw [integral_sub (hh.tendsto_integral h3 h4).1 (hh'.tendsto_integral h3 h4).1,
    integral_sub (hf.tendsto_integral h1 h2).1 (hf'.tendsto_integral h1 h2).1,
    isWeakSolution_iff.1 hfh ψ hψ hc, isWeakSolution_iff.1 hfh' ψ hψ hc]
  ring

variable [SigmaCompactSpace M]

/-- **Smooth functions.** -/
theorem isWeakSolution_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W)
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    IsWeakSolution he γ f fun x => ∑ k, γ k (frameDeriv e k f x) := fun ψ hψ hc => by
  have := isLocallyFiniteMeasure_frameVolume he
  have hγ : ∀ k, ContMDiff I 𝓘(ℝ, W) ∞ fun x => γ k (f x) := fun k =>
    (γ k).contDiff.comp_contMDiff hf
  have hd : ∀ k x, γ k (frameDeriv e k f x) = frameDeriv e k (fun y => γ k (f y)) x := fun k x =>
    (frameDeriv_clm_apply e k (γ k) (hf.mdifferentiableAt (by simp))).symm
  have hdc : ∀ k {g : M → W}, ContMDiff I 𝓘(ℝ, W) ∞ g → Continuous (frameDeriv e k g) :=
    fun k g hg => continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hg
      (by simp)
  have h1 : ∀ k, ∫ x, ⟪γ k (frameDeriv e k f x), ψ x⟫ ∂frameVolume e = -∫ x, ⟪γ k (f x),
      frameDeriv e k ψ x + frameDivergence he k x • ψ x⟫ ∂frameVolume e := fun k => by
    have h2 := FrameDiracType.integral_inner_frameDeriv he k hψ (hγ k) hc
    have c1 : Integrable (fun x => ⟪ψ x, frameDeriv e k (fun y => γ k (f y)) x⟫) (frameVolume e) :=
      (hψ.continuous.inner (hdc k (hγ k))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hc fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])
    have c2 : Integrable (fun x => ⟪ψ x, frameDivergence he k x • γ k (f x)⟫) (frameVolume e) :=
      (hψ.continuous.inner ((continuous_frameDivergence he k).smul
        (hγ k).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hc fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])
    have c3 : Integrable (fun x => ⟪frameDeriv e k ψ x, γ k (f x)⟫) (frameVolume e) :=
      ((hdc k hψ).inner (hγ k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hc fun x hx => by
          rw [frameDeriv_eq_zero_of_notMem_tsupport e k hx, inner_zero_left])
    simp only [inner_add_right] at h2 ⊢
    rw [integral_add c1 c2] at h2
    have c4 : (fun x => ⟪γ k (f x), frameDeriv e k ψ x⟫ +
          ⟪γ k (f x), frameDivergence he k x • ψ x⟫) =
        fun x => ⟪frameDeriv e k ψ x, γ k (f x)⟫ + ⟪ψ x, frameDivergence he k x • γ k (f x)⟫ :=
      funext fun x => by
        rw [real_inner_comm, real_inner_smul_right, real_inner_smul_right, real_inner_comm (ψ x)]
    have c5 : (fun x => ⟪γ k (frameDeriv e k f x), ψ x⟫) =
        fun x => ⟪ψ x, frameDeriv e k (fun y => γ k (f y)) x⟫ := funext fun x => by
      rw [hd, real_inner_comm]
    rw [c4, c5, integral_add c3 c2]
    linarith
  have h2 : ∀ k, Integrable (fun x => ⟪γ k (frameDeriv e k f x), ψ x⟫) (frameVolume e) := fun k =>
    (((γ k).continuous.comp (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he
      k).continuous hf (by simp))).inner hψ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hc fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right])
  have h3 : ∀ k, Integrable (fun x => ⟪γ k (f x),
      frameDeriv e k ψ x + frameDivergence he k x • ψ x⟫) (frameVolume e) := fun k =>
    ((hγ k).continuous.inner ((hdc k hψ).add ((continuous_frameDivergence he k).smul
      hψ.continuous))).integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e k hx,
          smul_zero, add_zero, inner_zero_right])
  simp only [sum_inner]
  rw [integral_finsetSum _ fun k _ => h2 k, integral_finsetSum _ fun k _ => h3 k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => h1 k

end FurtherProofs.PropertyP
