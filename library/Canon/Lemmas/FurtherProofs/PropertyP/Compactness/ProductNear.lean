/-
Solutions of the perturbed equation of anti-self-duality with little energy on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SliceQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy

/-!
# Quiet solutions on product ends

On a product end of a framed four-manifold let the equation of anti-self-duality be perturbed by a
term of the connections on the slices, which has a quiet system of flat connections.  Then a
solution with little energy on a part of the end is exponentially close to one of them there, in a
twisted gauge.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isSlowSolution`: such solutions on the cylinder.
* `FurtherProofs.PropertyP.IsProductEnd.exists_near_Icc`: solutions between two times.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [T2Space N] [CompactSpace N] {P : Perturbation (I := I) e q}
  {S : SliceTerm hf q} {ρ : ℝ → ℝ}
  (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist f q)
  (ht : IsTwist e q) (hP : P.IsEndTerm S τ R j ρ) (hρ : ∀ t, 1 ≤ t → ρ t = 1) (hτ : Measurable τ)
include h he ht' ht hP hρ hτ

/-- **Solutions with little energy** on a part of the end are such solutions on the cylinder. -/
theorem isSlowSolution {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {T : Set ℝ}
    (hT : T ⊆ Ici 1) {ε : ℝ≥0}
    (h0 : ∀ z, τ z ∈ T → ∀ i, selfDualCurvature he A i z + P.toFun A i z = 0)
    (hε : ∫⁻ z in τ ⁻¹' T, ENNReal.ofReal (energyDensity he A z) ∂frameVolume e ≤ ε) :
    S.IsSlowSolution T (productForm R j A) ε where
  exists_isConnectionOver := ⟨Ioi 0, isOpen_Ioi, hT.trans (Ici_subset_Ioi.2 one_pos),
    h.isProductPart.isConnectionOver he ht ht' hA⟩
  eq_zero t i y hts := by
    have ht0 : 0 < t := one_pos.trans_le (hT hts)
    have h2 := hP.toFun_eq i y hA ht0
    rw [hρ t (hT hts), one_smul] at h2
    rw [h.selfDualCurvature_productForm hf he (p := (t, y)) ht0
      fun k => (hA k).1.mdifferentiable (by simp) _]
    refine (congrArg (_ + ·) h2.symm).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← smul_add, h0 _ (by rwa [h.height (t, y) ht0]), smul_zero]
  integral_le a b hab habT := by
    have := isLocallyFiniteMeasure_frameVolume hf
    have habS : Icc a b ⊆ Ioi 0 := habT.trans (hT.trans (Ici_subset_Ioi.2 one_pos))
    have hB := h.isProductPart.isConnectionOver he ht ht' hA
    have h1 := integrable_restrict_prod hf (a := a) (b := b) (F := fun p => ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ p‖ ^ 2)
        fun p hp => tendsto_finsetSum _ fun i _ => Tendsto.pow
          (hB.continuousAt_curvature hf isOpen_Ioi (habS hp) 0 i.succ).norm 2
    rw [intervalIntegral.integral_of_le hab, ← integral_prod _ h1,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => Finset.sum_nonneg fun _ _ => by
        positivity) h1.aestronglyMeasurable]
    refine ENNReal.toReal_le_coe_of_le_coe (le_trans ?_ hε)
    rw [lintegral_prod _ h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    refine le_trans ?_ (lintegral_mono_set (preimage_mono (Ioc_subset_Icc_self.trans habT)))
    rw [h.isProductPart.setLIntegral_eq hf he measurableSet_Ioc (Ioc_subset_Icc_self.trans habS) hτ
      hA.continuous_energyDensity.measurable.ennreal_ofReal]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal ?_
    rw [← h.energyDensity_productForm hf he (p := (t, y)) (habS (Ioc_subset_Icc_self ht))
      fun k => (hA k).1.mdifferentiable (by simp) _]
    exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)

/-- **Quiet solutions between two times** on a product end are close to a constant connection. -/
theorem exists_near_Icc {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} (hx : S.IsQuietSystem x) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > 0, ∃ K : ℝ, ∀ (A : Fin 4 → M → ℍ[ℝ]) (a b : ℝ),
      IsConnection I q A → 1 ≤ a → a + 2 ≤ b →
      (∀ z, τ z ∈ Icc a b → ∀ i, selfDualCurvature he A i z + P.toFun A i z = 0) →
      ∫⁻ z in τ ⁻¹' Icc a b, ENNReal.ofReal (energyDensity he A z) ∂frameVolume e ≤ ε →
      ∃ k, ∃ v : M → ℍ[ℝ], IsTwisted q v ∧
        ∀ X z, τ z ∈ Icc (a + 1) (b - 1) → IsConstantAt R j X (x k) (τ z) →
          ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v z ∧ ‖v z‖ = 1 ∧
            ‖toForm (gaugeTransform e v A - X) z‖ ≤ K * Real.exp (-δ * min (τ z - a) (b - τ z)) ∧
            √(energyDensity he A z) ≤ K * Real.exp (-δ * min (τ z - a) (b - τ z)) := by
  obtain ⟨ε, hε, δ, hδ, K, H⟩ := hx.exists_near_Icc
  refine ⟨⟨ε, hε.le⟩, hε, δ, hδ, 2 * K, fun A a b hA ha hab h0 hE => ?_⟩
  obtain ⟨k, w, hws, hw, hq⟩ := H (productForm R j A) a b hab
    (h.isSlowSolution he ht' ht hP hρ hτ hA (fun t ht => ha.trans ht.1) h0 hE)
  obtain ⟨v, hvt, hv⟩ := h.isProductPart.exists_near_of_isQuietSlice he ht' hA hws hw
    (fun t ht => one_pos.trans_le (ha.trans (by linarith [ht.1]))) hq
  exact ⟨k, v, hvt, fun X z hz hX => by simpa only [mul_assoc] using hv X z hz hX⟩

end IsProductEnd

end FurtherProofs.PropertyP
