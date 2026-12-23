/-
Approximate solutions near a solution are close to it at all points of compact sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SliceNear
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation

/-!
# Approximate solutions are uniformly close

Let `B` be a bounded solution of the perturbed equation of anti-self-duality whose covariant
derivative bounds twisted functions.  An approximate solution which is close to `B` in `L²` and in
`L⁴` has a transform which is close to `B` at all points of a compact set, if its self-dual
curvature is bounded near this set.

## Main results

* `FurtherProofs.PropertyP.exists_forall_norm_gaugeTransform_sub_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A B : Fin 4 → M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The inverse of a gauge transformation carries the transform back. -/
theorem gaugeTransform_inv_eq {v : M → ℍ[ℝ]} (hv : v ∈ gaugeGroup I q)
    (h : gaugeTransform e v B = A) : gaugeTransform e (fun x => (v x)⁻¹) A = B := by
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have h1 : (v * fun y => (v y)⁻¹) = 1 := funext fun y => mul_inv_cancel₀ (h0 y)
  rw [← h, ← gaugeTransform_mul (hv.1.mdifferentiable (by simp))
    ((inv_mem_gaugeGroup hv).1.mdifferentiable (by simp)) h0, h1, gaugeTransform_one]

/-- An elliptic inequality for the difference of a connection and a transform of `B` in its slice,
in the gauge of `B`. -/
theorem norm_sum_deformationSymbol_twistForm_le (hA : IsConnection I q A) {v : M → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup I q) {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hvB : gaugeTransform e v B = A + components w) {x : M} (hs : sliceEquation he P A w x = 0) :
    ‖∑ k, deformationSymbol k (frameDeriv e k (fun y => twistForm v y (w y)) x)‖ ≤
      ‖deformationPotential he B x‖ * ‖w x‖ + 2 * ‖w x‖ ^ 2 +
        ‖selfDualForm (selfDualCurvature he A + P.toFun (A + components w)) x‖ := by
  have h1 (k : Fin 4) : frameDeriv e k (fun y => twistForm v y (w y)) x =
      twistForm v x (frameDeriv e k w x) + frameDeriv e k (twistForm v) x (w x) := by
    have h2 := frameDeriv_fun_bilin e k (ContinuousLinearMap.id ℝ (FormSpace →L[ℝ] FormSpace))
      ((contMDiff_twistForm hv).mdifferentiableAt (x := x) (by simp))
      (hw.mdifferentiableAt (by simp))
    exact h2.trans (add_comm _ _)
  have h2 := deformation_twistForm hv he (A + components w) x (w x) fun k => frameDeriv e k w x
  rw [gaugeTransform_inv_eq hv hvB] at h2
  have h3 : deformationPotential he (A + components w) x (w x) =
      deformationPotential he A x (w x) + formBracket (w x) (w x) := by
    have h4 : WithLp.toLp 2 (fun i => (A + components w) i x) =
        WithLp.toLp 2 (fun i => A i x) + w x := rfl
    rw [deformationPotential_eq he (A + components w), deformationPotential_eq he A, h4, map_add,
      add_apply, add_apply, add_apply, add_assoc]
  have h4 : selfDualForm (selfDualCurvature he A + P.toFun (A + components w)) x =
      sliceEquation he P A 0 x + variation P A w x := by
    rw [sliceEquation_zero, variation, ← selfDualForm_add]
    congr 1
    abel
  have h5 := sliceEquation_eq (he := he) (P := P) hA hw x
  have h6 : ∑ k, deformationSymbol k (frameDeriv e k w x) +
      deformationPotential he (A + components w) x (w x) = (1 / 2 : ℝ) • formBracket (w x) (w x) -
        selfDualForm (selfDualCurvature he A + P.toFun (A + components w)) x := by
    rw [hs] at h5
    rw [h3, h4]
    linear_combination (norm := module) (-1 : ℝ) • h5
  have h7 : ∑ k, deformationSymbol k (frameDeriv e k (fun y => twistForm v y (w y)) x) =
      twistForm v x ((1 / 2 : ℝ) • formBracket (w x) (w x) -
        selfDualForm (selfDualCurvature he A + P.toFun (A + components w)) x) -
          deformationPotential he B x (twistForm v x (w x)) := by
    rw [← h6, ← h2, add_sub_cancel_right]
    simp only [h1]
  rw [h7]
  have h8 := hv.2.1 x
  refine (norm_sub_le _ _).trans ?_
  rw [norm_twistForm_apply h8]
  have h9 := (deformationPotential he B x).le_opNorm (twistForm v x (w x))
  rw [norm_twistForm_apply h8] at h9
  have h10 := norm_sub_le ((1 / 2 : ℝ) • formBracket (w x) (w x))
    (selfDualForm (selfDualCurvature he A + P.toFun (A + components w)) x)
  linarith [norm_half_formBracket_self_le (w x)]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G]

/-- **Approximate solutions near a solution** `B` have transforms which are close to `B` on a
compact set, if their self-dual curvature is bounded near this set. -/
theorem exists_forall_norm_gaugeTransform_sub_le (hE : finrank ℝ E = 4) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hB : IsSolution he P B) (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hR : ∃ R : ℝ, ∀ i x, ‖B i x‖ ≤ R) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q B C₀) {O K : Set M} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (Λ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (L : Set M), IsConnection I q A →
      Integrable (energyDensity he A) (frameVolume e) →
      (∃ C : ℝ, ∀ i x, ‖selfDualCurvature he A i x‖ ≤ C) →
      (∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
        eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) p (frameVolume e) ≤ ε) →
      IsClose e L A B ε → (∀ x ∈ O, ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      ∃ v ∈ gaugeGroup I q, ∀ x ∈ K, ‖toForm (gaugeTransform e v A - B) x‖ ≤ δ := by
  obtain ⟨R, hR⟩ := hR
  set μ := frameVolume e
  set c := 64 * (N₀ + R)
  have hc (x : M) : ‖deformationPotential he B x‖ ≤ c :=
    norm_deformationPotential_le (hN₀ x) fun i => hR i x
  set D : ℝ := 3 * Λ + P.bound
  obtain ⟨ε₂, hε₂, hsup⟩ := isDiracSymbol_deformationSymbol.exists_norm_le_of_eLpNorm_le he hK hO
    hKO (B := |c| + 2 + D) (by positivity) hδ
  obtain ⟨ε₃, hε₃, hslice⟩ :=
    exists_gaugeTransform_eq_add hE ht hχ hτ hB hN₀ hS ⟨R, hR⟩ hgap hε₂
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun A L hA hint hC herr hclose hΛ => ?_⟩
  have h23 : ((min ε₂ ε₃ : ℝ≥0) : ℝ≥0∞) ≤ ε₃ := ENNReal.coe_le_coe.2 (min_le_right _ _)
  obtain ⟨v, hv, w, hw, hwI, hs, hvB, hw2, hw4⟩ := hslice A L hA hint hC
    (fun p hp => (herr p hp).trans h23) (hclose.mono subset_rfl h23)
  have hi := inv_mem_gaugeGroup hv
  have hd (x : M) :
      toForm (gaugeTransform e (fun y => (v y)⁻¹) A - B) x = -twistForm v x (w x) := by
    rw [← gaugeTransform_inv_eq hv hvB]
    ext i : 1
    simp only [toForm_apply, Pi.sub_apply, gaugeTransform, Pi.add_apply, components, PiLp.neg_apply,
      twistForm_apply, inv_inv, mul_add, add_mul]
    abel
  refine ⟨_, hi, fun x hx => ?_⟩
  rw [hd, norm_neg]
  set b : M → FormSpace := fun x => twistForm v x (w x)
  have hbw (x : M) : ‖b x‖ = ‖w x‖ := norm_twistForm_apply (hv.2.1 x) _
  set g : M → FormSpace := selfDualForm (selfDualCurvature he A + P.toFun (A + components w))
  have hgD (x : M) (hx : x ∈ O) : ‖g x‖ ≤ D := by
    have h1 : ‖selfDualForm (selfDualCurvature he A) x‖ ≤ 3 * Λ := by
      refine (norm_le_sum_norm _).trans ?_
      rw [Fin.sum_univ_succ]
      refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => hΛ x hx i)).trans_eq ?_
      simp
    simp only [g, selfDualForm_add]
    exact norm_add_le_of_le h1 (P.norm_selfDualForm_le (hA.add hwI) x)
  refine hsup b (((contMDiff_twistForm hv).clm_apply hw).of_le (by simp)).contMDiffOn
    (fun y hy => ?_) ?_ x hx
  · refine (norm_sum_deformationSymbol_twistForm_le hA hv hw hvB (congrFun hs y)).trans ?_
    have h1 := mul_le_mul_of_nonneg_right ((hc y).trans (le_abs_self c)) (norm_nonneg (w y))
    have h2 : 0 ≤ D := by positivity
    rw [hbw]
    nlinarith [hgD y hy, norm_nonneg (w y), sq_nonneg ‖w y‖, abs_nonneg c,
      mul_nonneg h2 (norm_nonneg (w y)), mul_nonneg h2 (sq_nonneg ‖w y‖),
      mul_nonneg (abs_nonneg c) (sq_nonneg ‖w y‖)]
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact (eLpNorm_congr_norm_ae (ae_of_all _ hbw)).trans_le hw4

end FurtherProofs.PropertyP
