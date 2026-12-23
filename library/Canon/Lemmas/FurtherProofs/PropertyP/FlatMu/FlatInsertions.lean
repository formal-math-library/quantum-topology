/-
The solutions with insertions near a peak of the slice term of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantSolution
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.MovedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakFrame
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.KernelExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Regular

/-!
# Solutions with insertions near a peak

The frame `f'` of the slices may be another than the frame `f` of the neck.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_forall_mem_insertionsNear`: there are no others
  than the peak with its zeros.
-/

open scoped ContDiff Quaternion
open Set Manifold
open InstantonFloer.Closed (OrientedFrame matForm)
open FarTopology.InstantonClosed (matForm_transition_symm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f f' : OrientedFrame o}
  [MulAction (Fin 2 → ℤˣ) N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {O : Set M} {p : M → ℂ} {ι ν : Type*} [Fintype ν]
  {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {σ : ℤˣ}

/-- **The solutions with insertions** near a peak are the peak with one of its zeros. -/
theorem IsProductPart.exists_forall_mem_insertionsNear [Unique ι]
    (h : IsProductPart (Fin 2 → ℤˣ) f'.toFun e univ τ R j) (ht : IsTwist e pairTwist)
    (ht' : IsTwist f'.toFun pairTwist) (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (hs : IsNeckSection f.isFrame σ up low d d' γ w)
    (hχ0 : χ 0 = 1) (hp : IsSlicePlace (Fin 2 → ℤˣ) up low j O p) :
    ∃ ε > 0, ∀ κ (hκ : IsLoopProfile κ), (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) →
      ∀ (ρ : ℝ → ℝ) (P : Perturbation (I := I) e pairTwist) (A₀ : Fin 4 → M → ℍ[ℝ])
        (B : Fin 3 → N → ℍ[ℝ]), IsTurn ρ →
        P.IsProductTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht') R j ρ →
        (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O
          p).IsAdmissible P →
        IsNeckPeak f.isFrame σ up B → IsConnection I pairTwist A₀ →
        (∀ t y, productForm R j A₀ 0 (t, y) = 0) →
        (∀ t, sliceForm R j A₀ t = matForm (f.transition f') B) →
        ∀ z ∈ insertionsNear he P
          (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p) A₀,
          IsGaugeEquivalent e pairTwist z.1 A₀ ∧ ∃ k, z.2 = fun _ => j (0, neckZero d d' up k) := by
  obtain ⟨ε, hε, h₀⟩ := h.exists_curvature_eq_zero (he := he) ht ht'
  obtain ⟨C₁, hC₁, h₁⟩ := hN.exists_isPeak_moved ht' σ
  obtain ⟨C₂, hC₂, h₂⟩ := hN.exists_function_sub_le ht' hs
  refine ⟨ε / (C₁ + C₂), by positivity,
    fun κ hκ hκε ρ P A₀ B hρ hP hCP hB hA₀ h0 hA₀B z ⟨hz, hzO, hz0⟩ => ?_⟩
  have hw := hs.isTransportWeight.inFrame (he := f.isFrame) (he' := f'.isFrame)
  have hε₁ : C₁ * (ε / (C₁ + C₂)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hε₂ : C₂ * (ε / (C₁ + C₂)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨y, hy, hzy⟩ : ∃ y ∈ neckSlice (Fin 2 → ℤˣ) up low, j (0, y) = z.2 default :=
    hp.zeros_eq.subset ⟨hzO default, congrArg Prod.snd (congrFun hz0 default)⟩
  have hval : ∀ {A}, IsConnection I pairTwist A →
      (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p).value pairTwist A
        z.2 = 0 → transportSum pairTwist γ w (matForm (f'.transition f) (sliceForm R j A 0)) y =
          0 := fun hA hA0 => by
    have h1 := h.value_sliceInsertion O p hw hχ0 hA hzy.symm
    rw [hA0] at h1
    exact (transportSum_inFrame _ _ _).symm.trans (congrArg Prod.fst h1).symm
  have hA : IsConnection (𝓡 3) pairTwist (sliceForm R j z.1 0) :=
    (h.isConnectionPath he ht ht' hz.1.isConnection contDiff_id fun _ => mem_univ _).isConnection 0
  obtain ⟨h3, h4⟩ := h₁ κ hκ _ B (by positivity) hκε hB
  have hB0 := curvature_matForm_eq_zero f f' (fun i => ⟨(hB.isConnection i).1,
    (hB.isConnection i).2.1⟩) hB.curvature_eq_zero
  have h5 := h₀ _ _ ρ P z.1 (h3.mono hε₁) (fun A hA => (h4 A hA).trans hε₁) hρ hP hz.1
    (h.charge_eq_zero_of_isNear ht ht' hz.1 hz.2 hA₀ h0 hA₀B hB0).le fun s hs' =>
      (h₂ κ hκ _ B (by positivity) hκε hB _ hA y hy (hval hz.1.isConnection hz0) s hs').trans
        (mul_le_mul_of_nonneg_right hε₂ (sq_nonneg s))
  have h6 : IsGaugeEquivalent e pairTwist z.1 A₀ := h.isGaugeEquivalent_of_curvature_eq_zero he ht
    ht' hz.1.isConnection hA₀ h0 hA₀B (fun i p => (h5 p.1).2 i p.2) hz.2.memLp_two
  refine ⟨h6, ?_⟩
  obtain ⟨u, hu, hu1⟩ := h6
  have h7 := hval hA₀ (by
    rw [← hu1, hCP.value_gaugeTransform ht he hz.1.isConnection hu, hz0, map_zero])
  rw [hA₀B, matForm_transition_symm, hN.transportSum_eq_zero_iff hs hB hy] at h7
  obtain ⟨k, rfl⟩ := h7
  exact ⟨k, funext fun i => by rw [Unique.eq_default i, hzy]⟩

end FurtherProofs.PropertyP
