/-
Smooth approximations of bounded twisted functions of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Approximation of twisted functions

A bounded twisted function of local class `L²_1` is a limit of bounded smooth twisted functions: the
averages over the group of smooth approximations.

## Main results

* `FurtherProofs.PropertyP.ConvergesLocally.twistAverage`: averages of a convergent sequence.
* `FurtherProofs.PropertyP.IsLocalJet.exists_twisted_approx`: the approximation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Finite sums of sequences which converge in the mean. -/
theorem convergesInMean_finsetSum {X V κ : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset κ) {F : κ → ℕ → X → V}
    {f : κ → X → V} (h : ∀ k, ConvergesInMean p ν (F k) (f k)) :
    ConvergesInMean p ν (fun n x => ∑ k ∈ s, F k n x) fun x => ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConvergesInMean.const (p := p) (ν := ν) (f := fun _ => (0 : V)) MemLp.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [Fintype G]
  [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Averages of a convergent sequence** converge. -/
theorem ConvergesLocally.twistAverage [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
    (ht : IsTwist e q) {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℕ → M → V} {f : M → V}
    (hF : ConvergesLocally p (frameVolume e) F f) : ConvergesLocally p (frameVolume e)
      (fun n => PropertyP.twistAverage r V₀ (F n)) (PropertyP.twistAverage r V₀ f) := by
  intro K hK
  refine (convergesInMean_finsetSum Finset.univ (F := fun g n x =>
    V₀.starProjection (r g⁻¹ (F n (g • x)))) (f := fun g x => V₀.starProjection (r g⁻¹ (f (g • x))))
    fun g => ?_).clm ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ V)
  set s := (fun x : M => g⁻¹ • x) ⁻¹' K
  have hs : IsCompact s := (ht.homeomorph g⁻¹).isCompact_preimage.2 hK
  have hsK : (fun x : M => g • x) ⁻¹' s = K := by
    ext x
    simp [s]
  have hg := (ht.measurePreserving g).restrict_preimage hs.measurableSet
  rw [hsK] at hg
  obtain ⟨h1, h2, h3⟩ := hF s hs
  refine ConvergesInMean.clm (V₀.starProjection ∘L r g⁻¹)
    ⟨fun n => (h1 n).comp_measurePreserving hg, h2.comp_measurePreserving hg, h3.congr fun n => ?_⟩
  exact (eLpNorm_comp_measurePreserving ((h1 n).sub h2).1 hg).symm

variable [T2Space M] {he : IsLocalFrameOn I E ∞ e univ}

/-- **Bounded twisted functions are approximated by bounded smooth twisted functions.** -/
theorem IsLocalJet.exists_twisted_approx (ht : IsTwist e q) {u : M → ℍ[ℝ]} {g : ι → M → ℍ[ℝ]}
    (h : IsLocalJet he u g) (hu : ∀ x, ‖u x‖ ≤ 1) (huq : IsTwisted q u) :
    ∃ w : ℕ → M → ℍ[ℝ], (∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w n)) ∧ (∀ n, IsTwisted q (w n)) ∧
      (∀ᵐ x ∂frameVolume e, Tendsto (fun n => w n x) atTop (𝓝 (u x))) ∧
      ConvergesLocally 2 (frameVolume e) w u ∧
      ∀ i, ConvergesLocally 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) := by
  obtain ⟨w, hw, hw2, hwae, hwu, hwd⟩ := h.exists_approx_bounded hu
  have hr : IsIsometricAction (twistValue q) (⊤ : Submodule ℝ ℍ[ℝ]) :=
    ⟨ht.isIsometricAction_twistValue.map_mul, ht.isIsometricAction_twistValue.norm_map,
      fun _ _ _ => Submodule.mem_top⟩
  have hav : twistAverage (twistValue q) ⊤ u = u := by
    rw [← average_starProjection hr]
    exact hr.isTwistedProjection.average_eq ⟨fun _ => Submodule.mem_top, huq⟩
  have hd : ∀ i n, twistAverage (twistValue q) ⊤ (frameDeriv e i (w n)) =
      frameDeriv e i (twistAverage (twistValue q) ⊤ (w n)) := fun i n => by
    funext x
    rw [← average_starProjection hr, ← average_starProjection hr]
    exact (ht.frameDeriv_average (hw n) i x).symm
  have hs : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (twistAverage (twistValue q) ⊤ (w n)) := fun n =>
    average_starProjection hr (w n) ▸ ht.contMDiff_average (hw n)
  refine ⟨fun n => twistAverage (twistValue q) ⊤ (w n), hs,
    fun n => (isCarried_twistAverage hr (w n)).smul, ?_, ?_, fun i => ?_⟩
  · filter_upwards [ht.ae_smul hwae] with x hx
    rw [← hav]
    refine (tendsto_finsetSum _ fun g _ => ?_).const_smul _
    exact (((⊤ : Submodule ℝ ℍ[ℝ]).starProjection ∘L twistValue q g⁻¹).continuous.tendsto _).comp
      (hx g)
  · have h1 := hwu.twistAverage ht (r := twistValue q) (V₀ := ⊤)
    rwa [hav] at h1
  · have h1 := (hwd i).twistAverage ht (r := twistValue q) (V₀ := ⊤)
    simp only [hd] at h1
    refine fun K hK => (h1 K hK).congr (fun n => ae_eq_refl _) (ae_restrict_of_ae ?_)
    have h2 := ht.isWeakFrameDeriv_twistAverage (r := twistValue q) (V₀ := ⊤)
      (h.isWeakFrameDeriv i)
    rw [hav] at h2
    exact h2.ae_eq (h.isWeakFrameDeriv i)

end FurtherProofs.PropertyP
