/-
All solutions with insertions for small perturbations on the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.LocalSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedList

/-!
# Solutions with insertions and perturbations on the ends

Let the equation of anti-self-duality without perturbation have finitely many solutions with
insertions, up to gauge transformations, and let the linearised problems with the weight
`exp (δ τ)` be invertible.  For a small perturbation on the ends let every solution with insertions
be close to one of these.  Then there is exactly one near each of them, these are regular, and their
relative signs are the products of the signs of the problems with the weight.

## Main result

* `FurtherProofs.PropertyP.exists_insertions_of_weight`: the solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {τ : M → ℝ} {δ : ℝ} [Fintype G]
  {A₀ : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} {ι κ Φ : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ}
  {α : Type*} [Finite α] {A : α → Fin 4 → M → ℍ[ℝ]} {x : α → ι → M}
  {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  (ht : IsTwist e q) (hA : ∀ k, IsConnection I q (A k))
  (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)

/-- **Solutions with insertions and small perturbations on the ends**: they correspond to those
without perturbation if the linearised problems with the weight are invertible there. -/
theorem exists_insertions_of_weight (hE : finrank ℝ E = 4) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hτt : HasTranslations e τ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible (0 : Perturbation (I := I) e q))
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hAx : ∀ k, (A k, x k) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → x k = x j → k = j)
    (hgap : ∀ k, ∃ C, HasGap (I := I) e q (A k) C)
    (hl : ∀ k, IsInsertionLinearization 0 C (A k) (x k) (deformationOperator ht (hA k) (hm k))
      (l k))
    (hT : ∀ k, (weightedProblem (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG
      hδ).IsInvertible) (b : ℝ≥0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ P : Perturbation (I := I) e q, C.IsAdmissible P →
      (∀ k, P.IsSmallAt δ ht (hA k) (hm k) hK₀ hd hτ hτG b r) →
      (∀ z ∈ insertionsNear he P C A₀, ∃ k B, ∃ v : ι → ℍ[ℝ],
        IsGaugeEquivalent e q z.1 B ∧ ‖v‖ ≤ r ∧
        (z.2 = fun i => frameShift e (x k i) (v i)) ∧
        eLpNorm (toForm (B - A k)) 2 (frameVolume e) ≤ r ∧
        eLpNorm (toForm (B - A k)) 4 (frameVolume e) ≤ r) →
      ∃ (B : α → Fin 4 → M → ℍ[ℝ]) (y : α → ι → M), IsSignedList he P C A₀ B y fun k =>
        weightedSign (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG hδ hs := by
  have := FiniteDimensional.complexToReal Φ
  -- the inverse operators
  obtain ⟨c, hc, hTc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ k, ∃ T : (TwistedJets (twistForm q) imaginaryForms he ×
      (ι → ℍ[ℝ])) ≃L[ℝ] TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ),
      weightedProblem (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG hδ = T ∧
        ∀ y, ‖T.symm y‖ ≤ c * ‖y‖ := by
    choose T hT using hT
    obtain ⟨b, hb⟩ := (finite_range fun k => ‖(T k).symm.toContinuousLinearMap‖).bddAbove
    refine ⟨|b| + 1, by positivity, fun k => ⟨T k, (hT k).symm, fun y =>
      ((T k).symm.toContinuousLinearMap.le_opNorm y).trans ?_⟩⟩
    gcongr
    linarith [hb ⟨k, rfl⟩, le_abs_self b]
  choose r₀ hr₀ hr using fun k => exists_insertion_of_weight ht (hA k) (hm k) hK₀ hd hτ hτG hδ hE
    hτt hS hχ hA₀ hC hrun (hAx k) (hgap k) (hl k) (hT k) b
  -- the radius
  set β : ℝ := 32 * K₀ ^ 2 + (4 * b + (4 * b * K₀) ^ 2)
  have hlim : ∀ {f : ℝ≥0 → ℝ} {b : ℝ}, Continuous f → f 0 = 0 → 0 < b →
      ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), f r ≤ b := fun hf h0 hb =>
    ((hf.tendsto' 0 0 h0).eventually_le_const hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨⟨hη₀, hηc⟩, hsep⟩, hη⟩ := (((eventually_all.2 fun k =>
    hlim (f := (↑)) (by fun_prop) rfl (NNReal.coe_pos.2 (hr₀ k))).and
    (hlim (f := fun r => 2 * (c * ((1 + β) * r))) (by fun_prop) (by simp) one_pos)).and
    (eventually_all.2 fun k => eventually_all.2 fun j =>
      eventually_isGaugeEquivalent (he := he) ht (hA k) (hA j) (x k) (x j))).and
      self_mem_nhdsWithin |>.exists
  choose ε hε hεη hsol using fun k => hr k η hη (hη₀ k)
  obtain ⟨r, hrε, hr0⟩ := (eventually_all.2 fun k => hlim (f := (↑)) (by fun_prop) rfl
    (NNReal.coe_pos.2 (hε k))).and self_mem_nhdsWithin |>.exists
  refine ⟨r, hr0, fun P hCP hP hclose => ?_⟩
  have hP' := fun k => (hP k).mono (hrε k)
  choose hch J w v hJ huniq using fun k => hsol k P hCP (hP' k)
  have hB : ∀ k, IsConnection I q (A k + components (w k)) := fun k =>
    (hA k).add (hJ k).1.isConnection
  have hBm : ∀ k, MemLp (deformationPotential he (A k + components (w k))) ∞ (frameVolume e) :=
    fun k => by
      obtain ⟨N, hN⟩ := hτt.exists_structureFunction_le he (hτ.isCompact_le 1)
      obtain ⟨K, hK⟩ := (hJ k).2.2.2.2.1.2.exists_norm_le_of_bounded hA₀
      exact memLp_top_deformationPotential (fun i => (hB k i).1.continuous) hN hK
  have hθ : ∀ k : α, 2 * (c * (η + sliceBound P K₀ * η)) ≤ 1 := fun k => by
    refine le_trans ?_ hηc
    have h1 := sliceBound_le (K₀ := K₀) (hP k).bound_le
    rw [add_mul, one_mul]
    gcongr
  have hnear := fun k D l₁ h => (hch k).isConjugateNear (D := D) (l' := l₁) ht (hA k) (hm k) hK₀
    hd hτ hτG hδ hCP (hP k).isTermOver ((congrArg norm (sliceDeriv_add_sub_weightedDeformation ht
      (hA k) (hm k) hK₀ hd hτ hτG)).trans_le ((hP' k).norm_deriv_le.trans (hεη k))) (hJ k).1
        (hJ k).2.2.2.1 (hJ k).2.1 (hBm k) (hJ k).2.2.1 h
  have hi := fun k => (hP k).index_eq.trans (index_of_border (hT k))
  refine ⟨fun k => A k + components (w k), fun k i => frameShift e (x k i) (v k i), fun k =>
    (hJ k).2.2.2.2, fun k => ?_, fun {z} hz => ?_, fun k j D D' l₁ l₂ h h' => ?_⟩
  · obtain ⟨T, hT, hTc⟩ := hTc k
    have h1 := isLinearization_sliceDeriv (P := P) ht (hB k) (hBm k) hK₀ hd
    have h2 := FloerAnalysis.isFredholm_add_compact (hP k).isFredholm
      (isCompactOperator_of_mem_approximable (sliceDeriv_add_mem_weightedOperators ht (hA k) (hm k)
        hK₀ hd (hP k).isTermOver hτ hτG hδ (hJ k).1 (hBm k)).1)
    rw [add_sub_cancel] at h2
    have := h2.1.finite_ker
    obtain ⟨l₁, hl₁⟩ := exists_isInsertionLinearization ht (hB k) (hBm k) hK₀ hd hCP (fun i =>
      hCP.domain_subset i ((hJ k).2.2.2.2.2.1 i)) h1
    exact ⟨(_, l₁), hl₁, (hnear k _ l₁ hl₁).isInvertible_border (injective_expJets (he := he) ht hτ
      hτG hδ) (denseRange_expLp (q := q) hτ hτG hδ) (hP k).isFredholm (hi k) hc (hθ k) hT hTc⟩
  · obtain ⟨k, B, v', hB', hv', hzv, h2, h4⟩ := hclose z hz
    have h5 : (r : ℝ≥0∞) ≤ ε k := by exact_mod_cast hrε k
    obtain ⟨h6, h7⟩ := huniq k z hz B v' hB' (hv'.trans (hrε k)) hzv (h2.trans h5) (h4.trans h5)
    refine ⟨k, ⟨h6, h7⟩, fun j hj => ?_⟩
    obtain ⟨h8, h9⟩ := hsep j k (hJ j).1 (hJ k).1 (hJ j).2.1 (hJ k).2.1 (hJ j).2.2.1 (hJ k).2.2.1
      (hj.1.symm.trans h6) (hj.2.symm.trans h7)
    exact hne j k h8 h9
  · obtain ⟨T, hT, hTc₁⟩ := hTc k
    obtain ⟨T', hT', hTc₂⟩ := hTc j
    exact (hnear k D l₁ h).relSign_eq_mul ht (hA k) (hm k) hK₀ hd hτ hτG hδ hs (hP k).isTermOver
      (hA j) (hm j) ((hAx j).1.2.trans (hAx k).1.2.symm) (hP k).isFredholm (hi k) hc (hθ k) hT hT'
      hTc₁ hTc₂ (hnear j D' l₂ h')

end FurtherProofs.PropertyP
