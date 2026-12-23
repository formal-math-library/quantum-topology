/-
Families of connections without concentration on manifolds with quiet ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cauchy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Limit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietPatch

/-!
# Families without concentration

A family of approximate solutions of the perturbed equation of anti-self-duality is considered along
an ultrafilter. If its energy does not concentrate at points, and if it is close to the models on
the ends, then it converges to a solution modulo gauge transformations.

## Main results

* `FurtherProofs.PropertyP.HasQuietEnds.exists_isSolution_isClose`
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
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] [MeasurableSpace M]
  [BorelSpace M] in
/-- The self-dual part of the curvature is bounded by the energy. -/
theorem norm_selfDualCurvature_le (he : IsLocalFrameOn I E₄ ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (i : Fin 3) (x : M) : ‖selfDualCurvature he A i x‖ ≤ 2 * √(energyDensity he A x) := by
  have h1 : ‖selfDualCurvature he A i x‖ ^ 2 ≤ ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖selfDualCurvature he A i x‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (energyDensity_nonneg he A x)]
  linarith [energyDensity_eq he A x, neg_abs_le (chargeDensity he A x),
    abs_chargeDensity_le he A x, energyDensity_nonneg he A x]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The self-dual curvature of a connection which is close to the models on the ends is bounded. -/
theorem IsQuiet.exists_norm_selfDualCurvature_le {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} {δ : ℝ≥0}
    (h : IsQuiet he q τ 𝓑 A t δ) (hA : IsConnection I q A) (hτ : IsCompact {x | τ x ≤ t}) :
    ∃ C : ℝ, ∀ i x, ‖selfDualCurvature he A i x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hτ.exists_bound_of_continuousOn
    (hA.continuous_energyDensity (he := he)).continuousOn
  refine ⟨2 * max √K δ, fun i x => (norm_selfDualCurvature_le he A i x).trans ?_⟩
  gcongr
  rcases le_or_gt (τ x) t with hx | hx
  · exact (Real.sqrt_le_sqrt ((le_abs_self _).trans (hK x hx))).trans (le_max_left _ _)
  · exact (h.energyDensity_le x hx).trans (le_max_right _ _)

/-- **Families without concentration on manifolds with quiet ends** converge to a solution. -/
theorem HasQuietEnds.exists_isSolution_isClose (hQ : HasQuietEnds he P τ 𝓑) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C : ℝ≥0}
    (hC : IsSobolevPiece I e univ C) {l : Ultrafilter κ} (hA : ∀ n, IsConnection I q (A n))
    (hint : ∀ᶠ n in l, Integrable (energyDensity he (A n)) (frameVolume e))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {S : Set M} (hS : S.Finite) (hF : ∀ x ∉ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V,
      ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ)
    (hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in l, IsQuiet he q τ 𝓑 (A n) t δ)
    (hfar : ∀ᶠ n in l, ∃ R, ∀ x, R < τ x → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p (frameVolume e)) l (𝓝 0)) :
    ∃ B, IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧ (∃ C, HasGap (I := I) e q B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε := by
  obtain ⟨δ₁, hδ₁, hb⟩ := hQ.exists_bounded
  obtain ⟨δ₂, hδ₂, hg⟩ := hQ.exists_hasGap
  obtain ⟨t₁, ht₁⟩ := hquiet δ₁ hδ₁
  obtain ⟨t₂, ht₂⟩ := hquiet δ₂ hδ₂
  obtain ⟨C₀, hC₀⟩ := hg t₂
  refine (PropertyP.exists_isSolution_isClose (by simp) ht hχ hτ hN₀ hC hA (C₀ := C₀)
    (fun ε hε => exists_gauge_of_isolated ht hA hE hS hF (fun ε hε => ?_) hε)
    (ht₁.mono fun n hn => ?_) hint (ht₁.mono fun n hn =>
      hn.exists_norm_selfDualCurvature_le (hA n) (hτ.isCompact_le _))
    (ht₂.mono fun n hn => hC₀ _ (hA n) hn) herr (hfar.mono fun n hn B w hB hBb hw hwI hw2 hw4 hwe =>
      hQ.tendsto_zero B w ?_ hBb ?_ hw hwI hw2 hw4 hwe)).imp fun B h =>
        ⟨h.1, h.2.1, ⟨_, h.2.2.1⟩, h.2.2.2⟩
  · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    obtain ⟨t, ht'⟩ := hquiet δ (ENNReal.coe_pos.1 hδ)
    obtain ⟨b, hb⟩ := (hS.image τ).bddAbove
    set r := max (max 1 t) (b + 1)
    have hr1 : 1 ≤ r := (le_max_left 1 t).trans (le_max_left _ _)
    obtain ⟨F, hF⟩ := exists_isPatch_of_isQuiet ht.ne_zero hA hτ.contMDiff.continuous hτG hQ.finite
      hQ.continuous (fun B hB => (hQ.exists_norm_le B hB).imp fun K hK i x hx =>
        hK i x (hr1.trans_lt hx)) (ht'.mono fun n hn =>
          hn.mono ((le_max_right 1 t).trans (le_max_left _ (b + 1))))
    have hU : {x | r < τ x}ᶜ = {x | τ x ≤ r} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    refine ⟨F, _, hU ▸ hτ.isCompact_le _, fun x hx => ?_, hF.mono subset_rfl ?_⟩
    · rw [hU]
      refine interior_maximal (fun y (hy : τ y < r) => hy.le)
        (isOpen_lt hτ.contMDiff.continuous continuous_const) ?_
      exact lt_max_of_lt_right ((hb (mem_image_of_mem τ hx)).trans_lt (lt_add_one b))
    · exact (mul_le_mul' le_rfl hδε.le).trans_eq
        (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  · obtain ⟨g, hg, K, hK⟩ := hb (A n) t₁ (hA n) hn
    exact ⟨_, ⟨g, hg, rfl⟩, K, hK⟩
  · obtain ⟨u, hu, rfl⟩ := hB
    exact (hA n).gaugeTransform ht he hu
  · obtain ⟨u, hu, rfl⟩ := hB
    obtain ⟨R, hR⟩ := hn
    refine ⟨R, fun x hx i => ?_⟩
    rw [selfDualCurvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
      (fun i => (hA n i).1), P.gaugeTransform i x (hA n) hu, ← add_mul, ← mul_add, hR x hx,
      mul_zero, zero_mul]

end FurtherProofs.PropertyP
