/-
The first-order jet of a continuously differentiable function on a closed manifold with a frame.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Manifold.SobolevJets

/-!
# First-order jets of continuously differentiable functions

On a closed manifold with a smooth frame `e`, the function `x ↦ (f x, (e i f) x)` of a `C¹` function
`f` is square integrable, and its class lies in the Sobolev space of jets.
-/

open MeasureTheory Set Manifold
open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along a field of the sum of two functions. -/
theorem frameDeriv_add {f g : M → V} (i : ι) (hf : MDifferentiable I 𝓘(ℝ, V) f)
    (hg : MDifferentiable I 𝓘(ℝ, V) g) (x : M) :
    frameDeriv e i (f + g) x = frameDeriv e i f x + frameDeriv e i g x := by
  rw [frameDeriv, mfderiv_add (hf x) (hg x)]
  rfl

/-- The derivative along a field of a multiple of a function. -/
theorem frameDeriv_const_smul {f : M → V} (i : ι) (hf : MDifferentiable I 𝓘(ℝ, V) f) (c : ℝ)
    (x : M) : frameDeriv e i (c • f) x = c • frameDeriv e i f x := by
  rw [frameDeriv, const_smul_mfderiv (hf x)]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Fintype ι]

/-- The jet of a `C¹` function on a closed manifold is square integrable. -/
theorem memLp_firstJet (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    MemLp (fun x => (f x, fun i => frameDeriv e i f x)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (hf.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf le_rfl)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The jet of a sum. -/
theorem toLp_firstJet_add (he : IsLocalFrameOn I E ∞ e univ) {f g : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (hg : ContMDiff I 𝓘(ℝ, V) 1 g) :
    (memLp_firstJet he (hf.add hg)).toLp _ =
      (memLp_firstJet he hf).toLp _ + (memLp_firstJet he hg).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x =>
    Prod.ext rfl (funext fun i => ?_))
  exact frameDeriv_add i (hf.mdifferentiable one_ne_zero) (hg.mdifferentiable one_ne_zero) x

/-- The jet of a multiple. -/
theorem toLp_firstJet_smul (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (c : ℝ) (hc : ContMDiff I 𝓘(ℝ, V) 1 (c • f)) :
    (memLp_firstJet he hc).toLp _ = c • (memLp_firstJet he hf).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x =>
    Prod.ext rfl (funext fun i => ?_))
  exact frameDeriv_const_smul i (hf.mdifferentiable one_ne_zero) c x

/-- The jet of a `C¹` function on a closed manifold lies in the Sobolev space of jets. -/
theorem toLp_firstJet_mem [BoundarylessManifold I M] [T2Space M] [CompleteSpace V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    (memLp_firstJet he hf).toLp _ ∈ frameSobolevJets V he := by
  have h := (memLp_firstJet he hf).coeFn_toLp
  refine fun i => (isWeakFrameDeriv_frameDeriv he i hf).congr ?_ ?_
  · filter_upwards [h] with x hx
    rw [hx]
  · filter_upwards [h] with x hx
    rw [hx]

end Published3
