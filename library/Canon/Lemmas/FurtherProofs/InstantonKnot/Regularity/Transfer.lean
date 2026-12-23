/-
Weak solutions and functions of class `L²_1` with small support along identifications of framed
manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakSolution

/-!
# Weak solutions along identifications

Let `j` identify open sets of two framed manifolds.  Functions with compact support in the target
are carried to the source and extended by zero; weak solutions of systems of first order stay weak
solutions, and functions of class `L²_1` stay in this class.

## Main results

* `FurtherProofs.InstantonKnot.exists_testFunction_of_isFrameIdentification`: test functions.
* `FurtherProofs.InstantonKnot.isWeakSolution_indicator`: weak solutions.
* `FurtherProofs.InstantonKnot.memFrameL2Sobolev_one_indicator`: the class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {e' : ι → (x : N) → TangentSpace I' x} {j : OpenPartialHomeomorph N M} {C : Set N}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsManifold I' ∞ N] in
/-- **Test functions along an identification**: a smooth function on the source agrees near a
compact set with one with compact support on the target. -/
theorem exists_testFunction_of_isFrameIdentification [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hj : IsFrameIdentification e' e j) (hC : IsCompact C)
    (hCj : C ⊆ j.source) {ψ : N → W} (hψ : ContMDiff I' 𝓘(ℝ, W) ∞ ψ) :
    ∃ φ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x ∈ C, φ (j x) = ψ x ∧ ∀ i, frameDeriv e i φ (j x) = frameDeriv e' i ψ x) ∧
      (∀ x ∈ j.source, ψ x = 0 → φ (j x) = 0) ∧ ∀ y ∉ j.target, φ y = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hK : IsCompact (j '' C) := hC.image_of_continuousOn (j.continuousOn.mono hCj)
  have hKj : j '' C ⊆ j.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact j.map_source (hCj hx)
  obtain ⟨L, hL, hKL, hLj⟩ := exists_compact_between hK j.open_target hKj
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I
    hK.isClosed hKL
  set φ : M → W := fun y => θ y • ψ (j.symm y)
  have hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ := fun y => by
    by_cases hy : y ∈ j.target
    · exact (θ.contMDiff y).smul ((hψ _).comp y
        (hj.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hy)))
    · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hy (hLj h)] with z hz
      simp only [φ, hθ0 z hz, zero_smul]
  have hφj : ∀ x ∈ C, φ ∘ j =ᶠ[𝓝 x] ψ := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 (j x), θ y = 1 :=
      hθ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem j hx))
    filter_upwards [(j.continuousAt (hCj hx)).eventually h1, j.open_source.mem_nhds (hCj hx)]
      with z hz hzj
    simp only [φ, Function.comp_apply, hz, one_smul, j.left_inv hzj]
  refine ⟨φ, hφ, HasCompactSupport.intro hL fun y hy => by simp only [φ, hθ0 y hy, zero_smul],
    fun x hx => ⟨(hφj x hx).eq_of_nhds, fun i => ?_⟩, fun x hx h0 => by
      simp only [φ, j.left_inv hx, h0, smul_zero], fun y hy => by
      simp only [φ, hθ0 y fun h => hy (hLj h), zero_smul]⟩
  rw [← hj.frameDeriv_comp (hCj hx) i (hφ.mdifferentiableAt (by simp))]
  unfold frameDeriv
  rw [(hφj x hx).mfderiv_eq]
  rfl

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [Fintype ι]

/-- **Integrals along an identification.** -/
theorem integral_eq_of_isFrameIdentification (hj : IsFrameIdentification e' e j) {F : M → W}
    {F' : N → W} (hF : AEStronglyMeasurable F (frameVolume e)) (h0 : ∀ y ∉ j.target, F y = 0)
    (h0' : ∀ x ∉ j.source, F' x = 0) (h : ∀ x ∈ j.source, F' x = F (j x)) :
    ∫ x, F' x ∂frameVolume e' = ∫ y, F y ∂frameVolume e := by
  have hr : AEStronglyMeasurable F (((frameVolume e').restrict j.source).map j) := by
    rw [hj.map_restrict]
    exact hF.restrict
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← hj.map_restrict,
    integral_map (hj.aemeasurable _) hr]
  exact setIntegral_congr_fun j.open_source.measurableSet h

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Weak solutions along an identification.** -/
theorem isWeakSolution_indicator {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hj : IsFrameIdentification e' e j) (hC : IsCompact C) (hCj : C ⊆ j.source)
    {γ : ι → V →L[ℝ] W} {f : M → V} {h : M → W} (hf : AEStronglyMeasurable f (frameVolume e))
    (hh : AEStronglyMeasurable h (frameVolume e)) (hf0 : ∀ y ∉ j '' C, f y = 0)
    (hh0 : ∀ y ∉ j '' C, h y = 0) (hfh : IsWeakSolution he γ f h) :
    IsWeakSolution he' γ (j.source.indicator (f ∘ j)) (j.source.indicator (h ∘ j)) := by
  have := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  intro ψ hψ _
  obtain ⟨φ, hφ, hφc, hφψ, -⟩ := exists_testFunction_of_isFrameIdentification hj hC hCj hψ
  have hnot : ∀ y ∉ j.target, y ∉ j '' C := by
    rintro y hy ⟨x, hx, rfl⟩
    exact hy (j.map_source (hCj hx))
  have hout : ∀ x ∈ j.source, x ∉ C → j x ∉ j '' C := by
    rintro x hx hxC ⟨z, hz, hzx⟩
    exact hxC (j.injOn (hCj hz) hx hzx ▸ hz)
  have hd : ∀ k, Continuous fun y => frameDeriv e k φ y + frameDivergence he k y • φ y := fun k =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hφ
      (by simp)).add ((continuous_frameDivergence he k).smul hφ.continuous)
  have h1 := integral_eq_of_isFrameIdentification hj (F := fun y => ⟪h y, φ y⟫)
    (F' := fun x => ⟪j.source.indicator (h ∘ j) x, ψ x⟫)
    (hh.inner hφ.continuous.aestronglyMeasurable)
    (fun y hy => by rw [hh0 y (hnot y hy), inner_zero_left])
    (fun x hx => by rw [indicator_of_notMem hx, inner_zero_left]) fun x hx => by
      rw [indicator_of_mem hx, Function.comp_apply]
      by_cases hxC : x ∈ C
      · rw [(hφψ x hxC).1]
      · rw [hh0 _ (hout x hx hxC), inner_zero_left, inner_zero_left]
  have h2 := integral_eq_of_isFrameIdentification hj
    (F := fun y => ∑ k, ⟪γ k (f y), frameDeriv e k φ y + frameDivergence he k y • φ y⟫)
    (F' := fun x => ∑ k, ⟪γ k (j.source.indicator (f ∘ j) x),
      frameDeriv e' k ψ x + frameDivergence he' k x • ψ x⟫)
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      ((γ k).continuous.comp_aestronglyMeasurable hf).inner (hd k).aestronglyMeasurable)
    (fun y hy => by simp [hf0 y (hnot y hy)])
    (fun x hx => by simp [indicator_of_notMem hx]) fun x hx => by
      rw [indicator_of_mem hx, Function.comp_apply]
      by_cases hxC : x ∈ C
      · simp only [(hφψ x hxC).1, (hφψ x hxC).2, hj.frameDivergence_eq (he := he) (he' := he') hx]
      · simp [hf0 _ (hout x hx hxC)]
  rw [h1, h2]
  exact hfh φ hφ hφc

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- **Lebesgue spaces along an identification.** -/
theorem memLp_indicator_of_isFrameIdentification {W : Type*} [NormedAddCommGroup W]
    (hj : IsFrameIdentification e' e j) {p : ℝ≥0∞} {F : M → W} (hF : MemLp F p (frameVolume e)) :
    MemLp (j.source.indicator (F ∘ j)) p (frameVolume e') := by
  have hr : MemLp F p (((frameVolume e').restrict j.source).map j) := by
    rw [hj.map_restrict]
    exact hF.restrict _
  exact (memLp_indicator_iff_restrict j.open_source.measurableSet).2
    (hr.comp_of_map (hj.aemeasurable _))

/-- **The class `L²_1` along an identification.** -/
theorem memFrameL2Sobolev_one_indicator [CompleteSpace V] [T2Space N]
    (hj : IsFrameIdentification e' e j) (hC : IsCompact C) (hCj : C ⊆ j.source) {f : M → V}
    (hf0 : ∀ y ∉ j '' C, f y = 0) (hf : MemFrameL2Sobolev he 1 f) :
    MemFrameL2Sobolev he' 1 (j.source.indicator (f ∘ j)) := by
  have := FiniteDimensional.complete ℝ E
  have := Manifold.locallyCompact_of_finiteDimensional I' (M := N)
  obtain ⟨hf2, g, hg⟩ := hf
  obtain ⟨L, hL, hCL, hLj⟩ := exists_compact_between hC j.open_source hCj
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I'
    hC.isClosed hCL
  have hg' : ∀ i, MemLp (fun x => θ x • j.source.indicator (g i ∘ j) x) 2 (frameVolume e') :=
    fun i => (memLp_indicator_of_isFrameIdentification hj (hg i).2).of_le
      (θ.contMDiff.continuous.aestronglyMeasurable.smul
        (memLp_indicator_of_isFrameIdentification hj (hg i).2).1)
        (ae_of_all _ fun x => by
          rw [norm_smul, Real.norm_of_nonneg (hθ x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hθ x).2)
  refine ⟨memLp_indicator_of_isFrameIdentification hj hf2, _, fun i => ⟨fun w hw _ => ?_, hg' i⟩⟩
  obtain ⟨φ, hφ, hφc, hφw, hφ0, hφt⟩ := exists_testFunction_of_isFrameIdentification hj hL hLj
    (ψ := fun x => θ x * w x) (θ.contMDiff.mul hw)
  obtain ⟨h1, h2, h3⟩ := (hg i).1 φ hφ hφc
  have hout : ∀ x ∈ j.source, x ∉ C → f (j x) = 0 := fun x hx hxC => hf0 _ (by
    rintro ⟨z, hz, hzx⟩
    exact hxC (j.injOn (hCj hz) hx hzx ▸ hz))
  have e1 : ∀ x ∈ j.source, w x • θ x • j.source.indicator (g i ∘ j) x = φ (j x) • g i (j x) :=
    fun x hx => by
      rw [indicator_of_mem hx, smul_smul, mul_comm, Function.comp_apply]
      by_cases hxL : x ∈ L
      · rw [(hφw x hxL).1]
      · rw [hφ0 x hx (by simp only [hθ0 x hxL, zero_mul]), hθ0 x hxL, zero_mul]
  have e2 : ∀ x ∈ j.source, (frameDeriv e' i w x + frameDivergence he' i x * w x) •
      j.source.indicator (f ∘ j) x =
        (frameDeriv e i φ (j x) + frameDivergence he i (j x) * φ (j x)) • f (j x) := fun x hx => by
    rw [indicator_of_mem hx, Function.comp_apply]
    by_cases hxC : x ∈ C
    · have h4 : (fun x => θ x * w x) =ᶠ[𝓝 x] w := by
        filter_upwards [hθ1.filter_mono (nhds_le_nhdsSet hxC)] with z hz
        rw [hz, one_mul]
      have h5 : frameDeriv e' i (fun x => θ x * w x) x = frameDeriv e' i w x := by
        unfold frameDeriv
        rw [h4.mfderiv_eq]
        rfl
      have hxL := interior_subset (hCL hxC)
      rw [(hφw x hxL).1, (hφw x hxL).2 i, h5, h4.eq_of_nhds,
        hj.frameDivergence_eq (he := he) (he' := he') hx]
    · rw [hout x hx hxC, smul_zero, smul_zero]
  have key : ∀ {F : M → V} {F' : N → V}, Integrable F (frameVolume e) →
      (∀ x ∉ j.source, F' x = 0) → (∀ x ∈ j.source, F' x = F (j x)) →
        Integrable F' (frameVolume e') := fun {F F'} hF h0 h => by
    refine (memLp_one_iff_integrable.1 (memLp_indicator_of_isFrameIdentification hj
      (memLp_one_iff_integrable.2 hF))).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx, Function.comp_apply, h x hx]
    · rw [indicator_of_notMem hx, h0 x hx]
  have n1 : ∀ x ∉ j.source, w x • θ x • j.source.indicator (g i ∘ j) x = 0 := fun x hx => by
    rw [indicator_of_notMem hx, smul_zero, smul_zero]
  have n2 : ∀ x ∉ j.source, (frameDeriv e' i w x + frameDivergence he' i x * w x) •
      j.source.indicator (f ∘ j) x = 0 := fun x hx => by rw [indicator_of_notMem hx, smul_zero]
  refine ⟨key h1 n1 e1, key h2 n2 e2, ?_⟩
  rw [integral_eq_of_isFrameIdentification hj h1.1 (fun y hy => by rw [hφt y hy, zero_smul]) n1 e1,
    integral_eq_of_isFrameIdentification hj h2.1 (fun y hy => ?_) n2 e2, h3]
  rw [hf0 y (by
    rintro ⟨x, hx, rfl⟩
    exact hy (j.map_source (hCj hx))), smul_zero]

end Integral

end FurtherProofs.InstantonKnot
