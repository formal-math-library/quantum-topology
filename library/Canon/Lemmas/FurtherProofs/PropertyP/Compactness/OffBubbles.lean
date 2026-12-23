/-
Approximate solutions converge uniformly off the points where their energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Bubbling
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.UniformClose
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit

/-!
# Convergence off the bubbles

Approximate solutions of the perturbed equation of anti-self-duality which are cut off where their
energy concentrates are close to a solution in `L²` and in `L⁴`.  Where they are not changed they
are close to it at all points of compact sets.

## Main results

* `FurtherProofs.PropertyP.exists_isTwisted_norm_gaugeTransform_sub_le`
* `FurtherProofs.PropertyP.IsBubbleLimit.convergesOn`
* `FurtherProofs.PropertyP.IsApproximateSolution.convergesOn_univ`: convergence without bubbles.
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
  {τ : M → ℝ} {B : Fin 4 → M → ℍ[ℝ]}

/-- **Connections which are cut off near a solution** are close to it at all points of a compact set
where they are not changed, if their self-dual curvature is bounded near this set. -/
theorem exists_isTwisted_norm_gaugeTransform_sub_le (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hB : IsSolution he P B) (hR : ∃ R : ℝ, ∀ i x, ‖B i x‖ ≤ R)
    (hgap : ∃ C, HasGap (I := I) e q B C) {L O : Set M} (hO : IsOpen O) (hL : IsCompact L)
    (hLO : L ⊆ O) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (A A' : Fin 4 → M → ℍ[ℝ]) (Z K : Set M), IsConnection I q A →
      IsCutNear he P A A' B Z K ε → Disjoint O Z →
      (∀ x ∈ O, ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      ∃ f : M → ℍ[ℝ], IsTwisted q f ∧ ∀ x ∈ L, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x ∧ ‖f x‖ = 1 ∧
        ∀ i, ‖gaugeTransform e f A i x - B i x‖ ≤ δ := by
  obtain ⟨C₀, hC₀⟩ := hgap
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_gaugeTransform_sub_le (by simp) ht hχ hτ hB hN₀ hS hR hC₀
    hO hL hLO Λ.toNNReal hδ
  refine ⟨ε, hε, fun A A' Z K hA hA' hOZ hΛ => ?_⟩
  obtain ⟨g, hg, hgB⟩ := hA'.exists_isClose
  have hA'c := hA'.isConnection
  have hF (i : Fin 3) (x : M) : ‖selfDualCurvature he (gaugeTransform e g A') i x‖ =
      ‖selfDualCurvature he A' i x‖ := by
    rw [selfDualCurvature_gaugeTransform he hg.1 (ne_zero_of_mem_gaugeGroup hg)
      fun i => (hA'c i).1]
    simp [hg.2.1 x]
  obtain ⟨v, hv, hvB⟩ := h (gaugeTransform e g A') K (hA'c.gaugeTransform ht he hg)
    (hA'.integrable.congr (ae_of_all _ fun x => (energyDensity_gaugeTransform hg hA'c x).symm))
    (hA'.exists_norm_le.imp fun C hC i x => (hF i x).trans_le (hC i x))
    (fun p hp => (eLpNorm_congr_norm_ae (ae_of_all _
      (norm_selfDualForm_gaugeTransform hA'c hg))).trans_le (hA'.eLpNorm_error_le p hp)) hgB
    fun x hx i => by
      rw [hF, hA'.norm_selfDualCurvature_eq hA (disjoint_left.1 hOZ hx)]
      exact (hΛ x hx i).trans (Real.le_coe_toNNReal Λ)
  obtain ⟨u, hu, huA⟩ := hA'.exists_gauge
  have hgv := (gaugeGroup I q).mul_mem hg hv
  refine ⟨u * (g * v), hu.mul ht.ne_zero (isTwisted_of_mem_gaugeGroup ht hgv), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := huA x (disjoint_left.1 hOZ (hLO hx))
  refine ⟨contMDiffAt_mul h1 (hgv.1 x), ?_, fun i => ?_⟩
  · rw [Pi.mul_apply, norm_mul, h2, hgv.2.1, one_mul]
  · have h4 : gaugeTransform e (u * (g * v)) A i x = gaugeTransform e (g * v) A' i x :=
      (gaugeTransform_mul_apply (h1.mdifferentiableAt (by simp))
        (hgv.1.mdifferentiableAt (by simp)) (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero)) A
          i).trans (congrArg (fun a => ((g * v) x)⁻¹ * a * (g * v) x +
            ((g * v) x)⁻¹ * frameDeriv e i (g * v) x) (h3 i).symm)
    rw [h4, gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hg)]
    exact (PiLp.norm_apply_le _ i).trans (hvB x hx)

omit [T2Space M] [Fintype G] in
/-- The group permutes the bubbles. -/
theorem IsBubbleLimit.smul_mem {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {ε₀ : ℝ} {κ : Type*} {l : Filter κ}
    [l.NeBot] {A : κ → Fin 4 → M → ℍ[ℝ]} {S : Set M} (h : IsBubbleLimit he P τ 𝓑 ε₀ l A S B)
    (hε₀ : 0 < ε₀) (hA : ∀ n, IsConnection I q (A n)) (ht : IsTwist e q) (g : G) {x : M}
    (hx : x ∈ S) : g • x ∈ S := by
  by_contra hgx
  obtain ⟨V, hV, hVn⟩ := h.exists_lintegral_le _ hgx ε₀ hε₀
  have h1 := (ht.contMDiff_smul g).continuous
  obtain ⟨n, hn, hn'⟩ := (hVn.and (h.lt_lintegral x hx _
    (h1.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV)))).exists
  refine hn'.not_ge (le_trans (le_of_eq ?_) ((lintegral_mono_set interior_subset).trans hn))
  rw [← (ht.measurePreserving g).setLIntegral_comp_preimage isOpen_interior.measurableSet
    ((hA n).continuous_energyDensity (he := he)).measurable.ennreal_ofReal]
  simp only [(hA n).energyDensity_smul ht]

/-- **Convergence off the bubbles.** -/
theorem IsBubbleLimit.convergesOn {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {ε₀ : ℝ} {κ : Type*} {l : Filter κ}
    {A : κ → Fin 4 → M → ℍ[ℝ]} {S : Set M} (h : IsBubbleLimit he P τ 𝓑 ε₀ l A S B) (hε₀ : 0 < ε₀)
    (hA : IsApproximateSolution he P τ ε₀ l A) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) : ConvergesOn e q l A B Sᶜ := by
  intro L hLS hL δ hδ
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L', hL', hLL', hL'S⟩ := exists_compact_between hL h.finite.isClosed.isOpen_compl hLS
  obtain ⟨Λ, hΛ⟩ := hA.exists_forall
  have h1 : ∀ᶠ n in l, ∀ x ∈ L', ∀ i, ‖selfDualCurvature he (A n) i x‖ ≤ Λ :=
    eventually_forall_of_isCompact hL' fun x hx =>
      (hΛ x (h.exists_lintegral_le x (hL'S hx) ε₀ hε₀)).imp fun V h => ⟨h.1, h.2.1⟩
  obtain ⟨ε, hε, h2⟩ := exists_isTwisted_norm_gaugeTransform_sub_le ht hχ hτ hN₀ hC₁ h.isSolution
    h.exists_norm_le h.exists_hasGap isOpen_interior hL hLL' Λ hδ
  obtain ⟨b, hb⟩ := hL'.exists_bound_of_continuousOn hτ.contMDiff.continuous.continuousOn
  obtain ⟨t, ht'⟩ := h.exists_isCutNear
  obtain ⟨K, Z, -, -, -, hZ, hZn⟩ := ht' ε (ENNReal.coe_pos.2 hε) L'ᶜ
    (hL'.isClosed.isOpen_compl.mem_nhdsSet.2 (subset_compl_comm.1 hL'S)) (b + 1)
  filter_upwards [h1, hZn] with n hn ⟨A', hA', _⟩
  refine h2 (A n) A' Z K (hA.isConnection n) hA' (disjoint_left.2 fun x hx hxZ => ?_) fun x hx =>
    hn x (interior_subset hx)
  rcases hZ hxZ with h3 | h3
  · exact h3 (interior_subset hx)
  · linarith [(le_abs_self _).trans (hb x (interior_subset hx)), show b + 1 ≤ τ x from h3]

/-- **Convergence without bubbles.**  If no energy concentrates and the connections solve the
equation far out, then they converge on all compact sets to a solution to which their transforms
come close. -/
theorem IsApproximateSolution.convergesOn_univ {ε₀ : ℝ} {κ : Type*} {l : Filter κ}
    {A : κ → Fin 4 → M → ℍ[ℝ]} (h : IsApproximateSolution he P τ ε₀ l A) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) {t : ℝ} (hfar : ∀ᶠ n in l, ∀ x, t < τ x → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    (hsmall : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y)
      ∂frameVolume e ≤ ENNReal.ofReal ε₀) (hB : IsSolution he P B)
    (hR : ∃ R : ℝ, ∀ i x, ‖B i x‖ ≤ R) (hgap : ∃ C, HasGap (I := I) e q B C)
    (hBc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ᶠ n in l, ∃ g ∈ gaugeGroup I q,
      IsClose e K (gaugeTransform e g (A n)) B ε) : ConvergesOn e q l A B univ := by
  intro L _ hL δ hδ
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  obtain ⟨C, hC⟩ := h.exists_energy_le
  have hA := h.isConnection
  obtain ⟨ε, hε, h1⟩ := exists_isTwisted_norm_gaugeTransform_sub_le ht hχ hτ hN₀ hC₁ hB hR hgap
    isOpen_univ hL (subset_univ L) (max Λ P.bound) hδ
  obtain ⟨K, hK⟩ := hBc ε (ENNReal.coe_pos.2 hε)
  have hlim := h.tendsto_eLpNorm hτ hfar hsmall
  filter_upwards [hK, hC, hfar, eventually_forall_of_isCompact (hτ.isCompact_le t) fun x _ =>
      (hΛ x (hsmall x)).imp fun V h => ⟨h.1, h.2.1⟩,
    (hlim 2 (by simp)).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε)),
    (hlim (12 / 5) (by simp)).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε))]
    with n ⟨g, hg, hgB⟩ hnC hnt hnΛ h2 h3
  have hn : ∀ i x, ‖selfDualCurvature he (A n) i x‖ ≤ max Λ P.bound := fun i x => by
    rcases le_or_gt (τ x) t with hx | hx
    · exact (hnΛ x hx i).trans (le_max_left _ _)
    · exact ((PiLp.norm_apply_le (selfDualForm (selfDualCurvature he (A n)) x) i.succ).trans
        (P.norm_selfDualCurvature_le (hA n) (hnt x hx))).trans (le_max_right _ _)
  refine h1 (A n) (A n) ∅ K (hA n) ⟨(IsCut.refl (hA n) ht.ne_zero).mono zero_le,
    (lintegral_ofReal_ne_top_iff_integrable
      ((hA n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (hnC.trans_lt ENNReal.coe_lt_top).ne,
    ⟨_, hn⟩, fun p hp => ?_, g, hg, hgB⟩ (disjoint_empty _) fun x _ i => hn i x
  rcases hp with rfl | rfl
  exacts [h2, h3]

end FurtherProofs.PropertyP
