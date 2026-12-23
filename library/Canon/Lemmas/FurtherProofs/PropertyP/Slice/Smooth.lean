/-
Weak gauge transformations between smooth forms are smooth.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakGauge

/-!
# Smoothness of weak gauge transformations

A weak gauge transformation which carries a smooth form to a smooth form is almost everywhere equal
to a gauge transformation: its derivatives are the values of a smooth field of linear maps on it,
so each of them is as regular as the function.

## Main result

* `FurtherProofs.PropertyP.IsWeakGauge.exists_mem_gaugeGroup`: smoothness.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A function of local class `L²_1` whose derivatives are the values of smooth fields of linear
maps on it is smooth. -/
theorem IsLocalJet.exists_contMDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : ι → M → V →L[ℝ] V} (hL : ∀ i, ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (L i))
    {f : M → V} (h : IsLocalJet he f fun i x => L i x (f x)) :
    ∃ v : M → V, ContMDiff I 𝓘(ℝ, V) ∞ v ∧ f =ᵐ[frameVolume e] v ∧
      ∀ i x, frameDeriv e i v x = L i x (v x) := by
  have := isOpenPosMeasure_frameVolume he
  have h0 : MemLocFrameL2Sobolev he 0 f := fun θ hθ hθc =>
    memLp_smul_of_restrict h.memLp hθ.continuous hθc
  obtain ⟨v, hv, hfv⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he (f := f)
    fun k => by
      induction k with
      | zero => exact h0
      | succ k ih =>
        exact MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv h0 h.locallyIntegrable
          h.isWeakFrameDeriv fun i => ih.clm_field (hL i)
  refine ⟨v, hv, hfv, fun i => congrFun ((Continuous.ae_eq_iff_eq (frameVolume e)
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hv (by simp))
    ((hL i).continuous.clm_apply hv.continuous)).1 ?_)⟩
  refine IsWeakFrameDeriv.ae_eq (isWeakFrameDeriv_frameDeriv he i (hv.of_le (by simp)))
    ((h.isWeakFrameDeriv i).congr hfv ?_)
  filter_upwards [hfv] with x hx
  rw [hx]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Weak gauge transformations between smooth forms are smooth.** -/
theorem IsWeakGauge.exists_mem_gaugeGroup (ht : IsTwist e q) {A B : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    {u : M → ℍ[ℝ]} (hu : IsWeakGauge he q A B u) :
    ∃ v ∈ gaugeGroup I q, u =ᵐ[frameVolume e] v ∧ gaugeTransform e v A = B := by
  have := isOpenPosMeasure_frameVolume he
  have hL : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (B i x) - ContinuousLinearMap.mul ℝ ℍ[ℝ] (A i x) :=
    fun i => ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contMDiff.comp (hB i)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contMDiff.comp (hA i))
  obtain ⟨v, hv, huv, hd⟩ := IsLocalJet.exists_contMDiff (f := u) hL (by simpa using hu.isLocalJet)
  have h1 : ∀ x, ‖v x‖ = 1 := congrFun ((Continuous.ae_eq_iff_eq (frameVolume e) hv.continuous.norm
    (continuous_const (y := (1 : ℝ)))).1 (huv.mono fun x hx => by
      simp only [← hx, hu.norm_eq_one]))
  have h0 : ∀ x, v x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [h1 x])
  refine ⟨v, ⟨hv, h1, fun g => congrFun ((Continuous.ae_eq_iff_eq (frameVolume e)
    ((hv.continuous.comp (ht.contMDiff_smul g).continuous).mul continuous_const)
    (continuous_const.mul hv.continuous)).1 ?_)⟩, huv, funext fun i => funext fun x => ?_⟩
  · filter_upwards [huv, (ht.measurePreserving g).quasiMeasurePreserving.ae huv] with x hx hgx
    have h2 := hu.smul_mul g x
    rwa [hx, hgx] at h2
  · rw [gaugeTransform, hd]
    simp only [sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (h0 x), one_mul]
    abel

end FurtherProofs.PropertyP
