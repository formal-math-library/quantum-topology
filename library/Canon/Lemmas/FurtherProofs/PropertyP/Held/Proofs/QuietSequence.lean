/-
Limits of connections with small self-dual curvature which are close to models on the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.UniformClose
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.NoBubble
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerExistence

/-!
# Families with small self-dual curvature

A family of connections whose self-dual curvature tends to zero, and which are close to models on
the ends of the manifold, converges to an anti-self-dual connection modulo gauge transformations, if
its charge is less than the order of the group.  Nothing is asked about the other anti-self-dual
connections on the ends.

## Main results

* `FurtherProofs.PropertyP.exists_isSolution_of_isQuiet`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

/-- **Families with small self-dual curvature** which are close to models on the ends converge to an
anti-self-dual connection, if their charge is small. -/
theorem exists_isSolution_of_isQuiet (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hr : HasTranslations e τ)
    (hO : ∀ x : M, HasOuterExtension I q x) (h𝓑 : 𝓑.Finite) (h𝓑c : ∀ B ∈ 𝓑, ∀ i, Continuous (B i))
    (h𝓑b : ∀ B ∈ 𝓑, ∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K)
    (hgap : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
      IsQuiet he q τ 𝓑 A t δ → HasGap (I := I) e q A C)
    {κ : Type*} {l : Ultrafilter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (hb : ∀ n, ∃ K : ℝ, ∀ i x, ‖A n i x‖ ≤ K)
    (hi : ∀ n, Integrable (energyDensity he (A n)) (frameVolume e)) {Λ : ℝ}
    (hΛ : ∀ᶠ n in l, ∀ y i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A n))) p (frameVolume e)) l (𝓝 0))
    {a : ℝ} (ha : a < Nat.card G) (hc : ∀ᶠ n in l, charge he (A n) ≤ a)
    (hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in l, IsQuiet he q τ 𝓑 (A n) t δ) :
    ∃ B, IsSolution he (0 : Perturbation (I := I) e q) B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε) ∧
      ConvergesOn e q l A B univ := by
  obtain ⟨N₀, hN₀⟩ := hr.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨S, hS⟩ := hr.exists_isSobolevPiece_univ he (by simp) hτ
  have h0 : ∀ B, selfDualCurvature he B + (0 : Perturbation (I := I) e q).toFun B =
      selfDualCurvature he B := fun B => add_zero _
  have hnorm : ∀ {a : Fin 3 → M → ℍ[ℝ]} {x : M}, (∀ i, ‖a i x‖ ≤ Λ) → ‖selfDualForm a x‖ ≤ 3 * Λ :=
    fun {a x} h => by
      refine (norm_le_sum_norm _).trans ?_
      rw [Fin.sum_univ_succ]
      refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
      simp
  have hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε :=
    fun x ε hε => exists_lintegral_le_of_charge_le ht hτ (hO x) hA hi hΛ (herr 2 (by simp)) ha hc hε
  have hpatch : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : κ → M → ℍ[ℝ]) (U : Set M), IsCompact Uᶜ ∧
      ∅ ⊆ interior Uᶜ ∧ IsPatch he q l A F U ∅ ε := fun ε hε => by
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    obtain ⟨t, ht'⟩ := hquiet δ (ENNReal.coe_pos.1 hδ)
    obtain ⟨F, hF⟩ := exists_isPatch_of_isQuiet ht.ne_zero hA hτ.contMDiff.continuous hτG h𝓑 h𝓑c
      (fun B hB => (h𝓑b B hB).imp fun K hK i x _ => hK i x) ht'
    have hU : {x | t < τ x}ᶜ = {x | τ x ≤ t} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    exact ⟨F, _, hU ▸ hτ.isCompact_le _, empty_subset _, hF.mono subset_rfl
      ((mul_le_mul' le_rfl hδε.le).trans_eq (ENNReal.mul_div_cancel two_ne_zero
        ENNReal.ofNat_ne_top))⟩
  have hfar : ∀ᶠ n in l, ∀ (B : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace),
      IsGaugeEquivalent e q (A n) B → (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → IsConnection I q (components w) →
      MemLp w 2 (frameVolume e) → MemLp w 4 (frameVolume e) →
      sliceEquation he (0 : Perturbation (I := I) e q) B w = 0 → Tendsto w (cocompact M) (𝓝 0) := by
    filter_upwards [hΛ] with n hn B w hB ⟨K, hK⟩ hw hwI hw2 hw4 hwe
    obtain ⟨u, hu, rfl⟩ := hB
    refine hr.tendsto_cocompact_of_sliceEquation hτ.contMDiff.continuous hτ.isCompact_le
      ((hA n).gaugeTransform ht he hu) (R := 0) (L := 3 * Λ) (fun x _ =>
        norm_deformationPotential_le (hN₀ x) fun i => hK i x) (fun x _ => ?_) hw hwI hw4
          fun x _ => congrFun hwe x
    have h1 := norm_selfDualForm_gaugeTransform (P := 0) (he := he) (hA n) hu x
    rw [h0, h0] at h1
    exact h1.trans_le (hnorm (fun i => hn x i))
  obtain ⟨δ, hδ, hgap⟩ := hgap
  obtain ⟨t, ht'⟩ := hquiet δ hδ
  obtain ⟨C₀, hC₀⟩ := hgap t
  obtain ⟨B, hB, hBb, hBg, hBc⟩ := PropertyP.exists_isSolution_isClose (by simp) ht hχ hτ hN₀ hS hA
    (fun ε hε => exists_gauge_of_isolated ht hA hE finite_empty
      (fun x _ => ⟨Λ, univ, univ_mem, hΛ.mono fun n hn y _ i => hn y i⟩) hpatch hε)
    (.of_forall fun n => ⟨A n, .refl _, hb n⟩) (.of_forall hi)
    (hΛ.mono fun n hn => ⟨Λ, fun i x => hn x i⟩) (ht'.mono fun n hn => hC₀ _ (hA n) hn)
    (by simpa only [h0] using herr) hfar
  refine ⟨B, hB, hBb, hBc, fun L _ hL η hη => ?_⟩
  obtain ⟨ε, hε, H⟩ := exists_forall_norm_gaugeTransform_sub_le (by simp) ht hχ hτ hB hN₀ hS hBb hBg
    isOpen_univ hL (subset_univ L) Λ.toNNReal hη
  obtain ⟨K, -, hK⟩ := hBc ε (ENNReal.coe_pos.2 hε)
  filter_upwards [hK, hΛ, (herr 2 (by simp)).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε)),
    (herr (12 / 5) (by simp)).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε))]
    with n ⟨g, hg, hgB⟩ hn h2 h3
  have hgA : ∀ i x, ‖selfDualCurvature he (gaugeTransform e g (A n)) i x‖ =
      ‖selfDualCurvature he (A n) i x‖ := fun i x => by
    rw [selfDualCurvature_gaugeTransform he hg.1 (ne_zero_of_mem_gaugeGroup hg)
      fun i => (hA n i).1]
    simp [hg.2.1 x]
  have hp : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (selfDualForm (selfDualCurvature he (A n) +
      (0 : Perturbation (I := I) e q).toFun (A n))) p (frameVolume e) ≤ ε := fun p hp => by
    rw [h0]
    rcases hp with rfl | rfl
    exacts [h2, h3]
  obtain ⟨v, hv, hvB⟩ := H _ K ((hA n).gaugeTransform ht he hg)
    ((hi n).congr (ae_of_all _ fun x => (energyDensity_gaugeTransform hg (hA n) x).symm))
    ⟨Λ, fun i x => (hgA i x).trans_le (hn x i)⟩ (fun p hp' => (eLpNorm_congr_norm_ae (ae_of_all _
      (norm_selfDualForm_gaugeTransform (hA n) hg))).trans_le (hp p hp')) hgB
    fun x _ i => (hgA i x).trans_le ((hn x i).trans (Real.le_coe_toNNReal Λ))
  · have hgv := (gaugeGroup I q).mul_mem hg hv
    refine ⟨g * v, isTwisted_of_mem_gaugeGroup ht hgv, fun x hx =>
      ⟨hgv.1 x, hgv.2.1 x, fun i => ?_⟩⟩
    rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hg)]
    exact (PiLp.norm_apply_le _ i).trans (hvB x hx)

end FurtherProofs.PropertyP
