/-
Solutions with insertions for small multiples of a slice term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Multiple
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Solutions

/-!
# Solutions with insertions and small multiples of a perturbation

Let the perturbation be a term of the slices which is small with a weight at the solutions of the
equation of anti-self-duality, and let the linearised problems with this weight be invertible there.
Then there is one solution with insertions near each of them, for small multiples of the
perturbation.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsTermOver.eventually_isSmallAt`: small multiples.
* `FurtherProofs.PropertyP.exists_isSignedList_smul`: all solutions with insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {τ : M → ℝ} {δ : ℝ} [Fintype G]
  {K₀ : ℝ≥0} {P : Perturbation (I := I) e q} (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

/-- **Small multiples of a perturbation are small**, if they do not change the index. -/
theorem Perturbation.IsTermOver.eventually_isSmallAt (hP : P.IsTermOver τ)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hPA : MemLp (fun y => Real.exp (δ * τ y) • selfDualForm (P.toFun A) y) 2 (frameVolume e))
    (hI : ∀ᶠ c : ℝ in 𝓝[>] 0, IsFredholm (sliceDeriv (c • P) ht hA hm hK₀ hd 0) ∧
      (sliceDeriv (c • P) ht hA hm hK₀ hd 0).toLinearMap.index =
        (weightedDeformation ht hA hm hτ hτG δ).toLinearMap.index) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ c : ℝ in 𝓝[>] 0,
      (c • P).IsSmallAt δ ht hA hm hK₀ hd hτ hτG (2 * P.majorant.bound) r := by
  have hsmall : ∀ b : ℝ, ∀ᶠ c in 𝓝[>] (0 : ℝ), c * b ≤ r := fun b =>
    ((((continuous_mul_const b).tendsto' 0 0 (zero_mul b)).eventually_le_const
      (NNReal.coe_pos.2 hr))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hI, Ioc_mem_nhdsGT one_pos, hsmall ‖perturbationDeriv P hA hK₀ ht hd 0‖,
    hsmall (eLpNorm (fun y => Real.exp (δ * τ y) • selfDualForm (P.toFun A) y) 2
      (frameVolume e)).toReal] with c hcI hc hc1 hc2
  have hcn : ‖c‖ = c := Real.norm_of_nonneg hc.1.le
  refine ⟨hP.smul c, mul_le_mul_left ?_ P.majorant.bound, ?_, hcI.1, hcI.2, ?_⟩
  · rw [← one_add_one_eq_two]
    gcongr
    rw [← NNReal.coe_le_coe, coe_nnnorm, hcn]
    exact hc.2
  · rw [perturbationDeriv_smul, norm_smul, hcn]
    exact hc1
  · have h1 : (fun y => Real.exp (δ * τ y) • selfDualForm ((c • P).toFun A) y) =
        c • fun y => Real.exp (δ * τ y) • selfDualForm (P.toFun A) y := funext fun y => by
      rw [Perturbation.smul_toFun, selfDualForm_smul, smul_comm]
      rfl
    rw [h1, eLpNorm_const_smul, ← ENNReal.ofReal_toReal hPA.2.ne, ← ofReal_norm, hcn,
      ← ENNReal.ofReal_mul hc.1.le, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hc2

variable {A₀ : Fin 4 → M → ℍ[ℝ]} {ι κ Φ α : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ}
  [Finite α] {A : α → Fin 4 → M → ℍ[ℝ]} {x : α → ι → M}
  {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  (hA : ∀ k, IsConnection I q (A k))
  (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e)) (hδ : 0 ≤ δ)

/-- **Solutions with insertions for small multiples of a perturbation** correspond to those without
perturbation, if the linearised problems with the weight are invertible there. -/
theorem exists_isSignedList_smul (hE : finrank ℝ E = 4) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hτt : HasTranslations e τ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hAx : ∀ k, (A k, x k) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → x k = x j → k = j)
    (hgap : ∀ k, ∃ C, HasGap (I := I) e q (A k) C)
    (hl : ∀ k, IsInsertionLinearization 0 C (A k) (x k) (deformationOperator ht (hA k) (hm k))
      (l k))
    (hT : ∀ k, (weightedProblem (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG
      hδ).IsInvertible)
    (hP : ∀ k, ∀ {r : ℝ≥0}, 0 < r → ∀ᶠ c : ℝ in 𝓝[>] 0,
      (c • P).IsSmallAt δ ht (hA k) (hm k) hK₀ hd hτ hτG (2 * P.majorant.bound) r) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ c : ℝ in 𝓝[>] 0,
      (∀ z ∈ insertionsNear he (c • P) C A₀, ∃ k B, ∃ v : ι → ℍ[ℝ],
        IsGaugeEquivalent e q z.1 B ∧ ‖v‖ ≤ r ∧
        (z.2 = fun i => frameShift e (x k i) (v i)) ∧
        eLpNorm (toForm (B - A k)) 2 (frameVolume e) ≤ r ∧
        eLpNorm (toForm (B - A k)) 4 (frameVolume e) ≤ r) →
      ∃ (B : α → Fin 4 → M → ℍ[ℝ]) (y : α → ι → M), IsSignedList he (c • P) C A₀ B y fun k =>
        weightedSign (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG hδ hs := by
  obtain ⟨r, hr, h⟩ := exists_insertions_of_weight ht hA hm hK₀ hd hτ hτG hδ hE hs hτt hS hχ hA₀
    hC.zero hrun hAx hne hgap hl hT (2 * P.majorant.bound)
  exact ⟨r, hr, (eventually_all.2 fun k => hP k hr).mono fun c hc hclose =>
    h (c • P) (hC.smul c) hc hclose⟩

end FurtherProofs.PropertyP
