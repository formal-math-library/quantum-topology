/-
Limits of approximate solutions on framed four-manifolds with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.BubbleCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OffBubbles
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietTorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Uhlenbeck's theorem on manifolds with torus ends

A sequence of approximate solutions of the perturbed equation of anti-self-duality with bounded
charge has a subsequence which converges to a solution off finitely many points, and each of these
points takes a unit of charge away.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_limit`
* `FurtherProofs.PropertyP.TwistedSpace.exists_limit`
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
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] {ν : Type*} [Finite ν] [Nonempty ν]
  {τ : M → ℝ} {Φ : ν → TorusEnd e G} {P : Perturbation (I := I) e q}

/-- **Uhlenbeck's theorem** on a manifold with torus ends. -/
theorem IsEndSystem.exists_limit (hτ : IsEndSystem τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q)
    (hP : P.HasCompactDomain) {R : ℝ} (hR : P.support ⊆ {x | τ x ≤ R})
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} {k Λ R₀ : ℝ} (hA : ∀ n, IsConnection I q (A n))
    (hE : ∀ n, Integrable (energyDensity he (A n)) (frameVolume e))
    (hk : ∀ n, charge he (A n) ≤ k)
    (hΛ : ∀ n i x, ‖selfDualCurvature he (A n) i x + P.toFun (A n) i x‖ ≤ Λ)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p (frameVolume e)) atTop (𝓝 0))
    (hend : ∀ t, ∀ᶠ n in atTop, ∀ i x, R₀ < τ x → τ x < t →
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0) :
    ∃ (B : Fin 4 → M → ℍ[ℝ]) (S : Set M) (φ : ℕ → ℕ), IsSolution he P B ∧ S.Finite ∧
      (∀ g : G, ∀ x ∈ S, g • x ∈ S) ∧ charge he B + S.ncard ≤ k ∧ StrictMono φ ∧
        ConvergesOn e q atTop (fun n => A (φ n)) B Sᶜ := by
  have hτ' := hτ.isExhaustion he
  obtain ⟨D, hD⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hD
  obtain ⟨C, hC⟩ := hτ.exists_isSobolevPiece_univ he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  have hx := hτ.hasOuterExtension he ht (Classical.arbitrary ν)
  obtain ⟨𝓑, h𝓑⟩ := hτ.exists_hasQuietEnds he ht hq hP hR
  obtain ⟨ε₁, hε₁, hlim⟩ := h𝓑.exists_isBubbleLimit ht hχ hτ' hτ.smul hN hC hx
  obtain ⟨ε₂, hε₂, hch⟩ := exists_charge_add_ncard_le_of_eventually (q := q) he
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set l := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  set μ := frameVolume e
  -- the perturbation
  have hPl : ∀ n x, ‖selfDualForm (P.toFun (A n)) x‖ ≤
      {x | τ x ≤ R}.indicator (fun _ => (P.bound : ℝ)) x := fun n x => by
    by_cases hx : x ∈ {x | τ x ≤ R}
    · rw [indicator_of_mem hx]
      exact P.norm_selfDualForm_le (hA n) x
    · have h1 : selfDualForm (P.toFun (A n)) x = 0 := by
        ext i : 1
        exact Fin.cases rfl (fun i => P.eq_zero i fun h => hx (hR h)) i
      rw [h1, norm_zero, indicator_of_notMem hx]
  have hPm : MemLp ({x | τ x ≤ R}.indicator fun _ => (P.bound : ℝ)) 2 μ :=
    memLp_indicator_const 2 (hτ.isCompact_le R).measurableSet _
      (.inr (hτ.isCompact_le R).measure_lt_top.ne)
  have herr2 : ∀ δ > 0, ∀ᶠ n in atTop, eLpNorm (selfDualForm
      (selfDualCurvature he (A n) + P.toFun (A n))) 2 μ ≤ ENNReal.ofReal δ := fun δ hδ =>
    ENNReal.tendsto_nhds_zero.1 (herr 2 (by simp)) _ (ENNReal.ofReal_pos.2 hδ)
  have hF : ∀ n i x, ‖selfDualCurvature he (A n) i x‖ ≤ Λ + P.bound := fun n i x => by
    rw [← add_sub_cancel_right (selfDualCurvature he (A n) i x) (P.toFun (A n) i x)]
    refine norm_sub_le_of_le (hΛ n i x) (le_trans ?_ (P.sum_norm_le (hA n) x))
    exact Finset.single_le_sum (f := fun i => ‖P.toFun (A n) i x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  -- the energy
  set r : ℝ := (1 + eLpNorm ({x | τ x ≤ R}.indicator fun _ => (P.bound : ℝ)) 2 μ).toReal
  have henergy : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (energyDensity he (A n) x) ∂μ ≤
      ENNReal.ofReal (r ^ 2 + 4 * Real.pi ^ 2 * k) := by
    filter_upwards [herr2 1 one_pos] with n hn
    have hc := fun i j => (contMDiff_curvature he (fun i => (hA n i).1) i j).continuous
    have hPc := fun i => (P.contMDiff i (hA n)).continuous
    have h1 : eLpNorm (selfDualForm (selfDualCurvature he (A n))) 2 (μ.restrict univ) ≤
        ENNReal.ofReal r := by
      have h2 : selfDualForm (selfDualCurvature he (A n)) =
          selfDualForm (selfDualCurvature he (A n) + P.toFun (A n)) -
            selfDualForm (P.toFun (A n)) := funext fun x => by
        rw [Pi.sub_apply, selfDualForm_add, add_sub_cancel_right]
      rw [Measure.restrict_univ, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, hPm.2.ne⟩), h2, ← ENNReal.ofReal_one]
      exact (eLpNorm_sub_le (continuous_selfDualForm fun i => ((hc _ _).add (hc _ _)).add
        (hPc i)).aestronglyMeasurable (continuous_selfDualForm hPc).aestronglyMeasurable
          one_le_two).trans (add_le_add hn (eLpNorm_mono_real (hPl n)))
    have h2 := integral_energyDensity_le_of_eLpNorm_le (hA n) (hE n) ENNReal.toReal_nonneg h1
    rw [setIntegral_univ, setIntegral_univ] at h2
    have h3 := hk n
    rw [charge, inv_mul_le_iff₀ (by positivity)] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal (hE n) (ae_of_all _ (energyDensity_nonneg he _))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have happ : IsApproximateSolution he P τ ε l A :=
    ⟨hA, ⟨_, henergy.filter_mono hl⟩, fun x => ⟨Λ + P.bound, univ, univ_mem, Eventually.of_forall
      fun n y _ i => (hF n i y).trans (le_add_of_nonneg_right (by positivity))⟩, ⟨Λ + P.bound,
      fun x _ => ⟨univ, univ_mem, Eventually.of_forall fun n y _ i => hF n i y, fun p hp => by
        rw [Measure.restrict_univ]
        exact (herr p hp).mono_left hl⟩⟩, ⟨R₀, fun t => ((hend t).filter_mono hl).mono
      fun n hn x hx hx' i => hn i x hx hx'⟩⟩
  obtain ⟨S, B, hB⟩ := hlim ε ⟨hε, min_le_left _ _⟩ happ
  obtain ⟨φ, hφ, hφB⟩ := (hB.convergesOn hε happ ht hχ hτ' hN hC).exists_strictMono hl
    hB.finite.isClosed.isOpen_compl
  refine ⟨B, S, φ, hB.isSolution, hB.finite, fun g x hx => hB.smul_mem hε hA ht g hx,
    hch ε ⟨hε, min_le_right _ _⟩ ht hτ' happ hB (fun x _ => hx x) (fun δ hδ => ⟨R + 1, ?_⟩)
      (Eventually.of_forall hk), hφ, hφB⟩
  filter_upwards [(herr2 δ hδ).filter_mono hl] with n hn
  refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem
    (isClosed_le continuous_const hτ'.contMDiff.continuous).measurableSet fun x hx => ?_)).trans_le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn)
  have h1 := hPl n x
  have h2 : x ∉ {x | τ x ≤ R} := fun h => by
    linarith [show R + 1 ≤ τ x from hx, show τ x ≤ R from h]
  rw [indicator_of_notMem h2] at h1
  rw [selfDualForm_add, norm_le_zero_iff.1 h1, add_zero]

/-- **Uhlenbeck's theorem** on a twisted space. -/
theorem TwistedSpace.exists_limit (X : TwistedSpace) (hX : X.IsConnected)
    (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (hP : P.HasCompactDomain)
    (hP' : ∃ R, P.support ⊆ {x | X.time x ≤ R}) {A : ℕ → Fin 4 → X → ℍ[ℝ]} {k Λ R₀ : ℝ}
    (hA : ∀ n, IsConnection (𝓡 4) pairTwist (A n))
    (hE : ∀ n, Integrable (energyDensity X.isLocalFrameOn (A n)) (frameVolume X.frame))
    (hk : ∀ n, charge X.isLocalFrameOn (A n) ≤ k)
    (hΛ : ∀ n i x, ‖selfDualCurvature X.isLocalFrameOn (A n) i x + P.toFun (A n) i x‖ ≤ Λ)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), ∀ i, Tendsto (fun n => eLpNorm (fun x =>
      selfDualCurvature X.isLocalFrameOn (A n) i x + P.toFun (A n) i x) p (frameVolume X.frame))
        atTop (𝓝 0))
    (hend : ∀ t, ∀ᶠ n in atTop, ∀ i x, R₀ < X.time x → X.time x < t →
      selfDualCurvature X.isLocalFrameOn (A n) i x + P.toFun (A n) i x = 0) :
    ∃ (B : Fin 4 → X → ℍ[ℝ]) (S : Set X) (φ : ℕ → ℕ), IsSolution X.isLocalFrameOn P B ∧
      S.Finite ∧ (∀ g : Fin 2 → ℤˣ, ∀ x ∈ S, g • x ∈ S) ∧
        charge X.isLocalFrameOn B + S.ncard ≤ k ∧ StrictMono φ ∧
          ConvergesOn X.frame pairTwist atTop (fun n => A (φ n)) B Sᶜ := by
  obtain ⟨R, hR⟩ := hP'
  have := hX.preconnectedSpace
  have : Nonempty (Fin X.card) := ⟨⟨0, hX.1⟩⟩
  refine X.isEndSystem.exists_limit X.isTwist hasNoInvariants_pairTwist hP hR hA hE hk hΛ
    (fun p hp => ?_) hend
  have h1 := tendsto_finsetSum Finset.univ fun i _ => herr p hp i
  rw [Finset.sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have hc := fun i j => (contMDiff_curvature X.isLocalFrameOn (fun i => (hA n i).1) i j).continuous
  refine (eLpNorm_mono_real (g := ∑ i, fun x => ‖selfDualCurvature X.isLocalFrameOn (A n) i x +
    P.toFun (A n) i x‖) fun x => ?_).trans ((eLpNorm_sum_le (fun i _ => (((hc _ _).add (hc _ _)).add
      (P.contMDiff i (hA n)).continuous).norm.aestronglyMeasurable)
        (one_le_and_ne_top hp).1).trans_eq (Finset.sum_congr rfl fun i _ => eLpNorm_norm _))
  refine (norm_le_sum_norm _).trans_eq ?_
  rw [Fin.sum_univ_succ, Finset.sum_apply]
  simp [selfDualForm]

end FurtherProofs.PropertyP
