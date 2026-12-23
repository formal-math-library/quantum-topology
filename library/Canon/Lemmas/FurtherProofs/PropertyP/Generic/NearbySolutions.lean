/-
The linearised equation at nearby solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart

/-!
# Regular solutions near a solution

The linearised equation at a solution of a family of equations, with some of the parameters as
variables, is onto at all nearby solutions if it is onto at one of them.  At a nearby solution it is
onto if the derivative of the equation with gauge fixing is.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.surjective_linearisation_smul`: gauge transformations.
* `FurtherProofs.PropertyP.SolutionSpace.IsTranslate.exists_transition`: changes of coordinates.
* `FurtherProofs.PropertyP.SolutionSpace.eventually_surjective_linearisation`: nearby solutions.
* `FurtherProofs.PropertyP.SolutionSpace.IsTranslate.surjective_linearisation`: the equation with
  gauge fixing.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ T : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C : ℝ≥0} [ht : Fact (IsTwist e q)] (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (a : T →L[ℝ] Λ)
  {y z : SolutionSpace he P A₀}

/-- **Gauge transformations** preserve regular solutions. -/
theorem surjective_linearisation_smul (g : nearGauge e q A₀)
    (h : Surjective (y.linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _))) :
    Surjective ((g • y).linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _)) := by
  have hu := g.2.1
  have hb := exists_norm_frameDeriv_le hu hA₀ g.2.2
  have hform : (g • y).form = gaugeTransform e (fun x => ((g.1 : M → ℍ[ℝ]) x)⁻¹) y.form := by
    rw [form_smul, ← funext (coe_inv_apply g.1)]
    rfl
  have hinv : (conjugateLp hu hb).IsInvertible := isInvertible_twistedField _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu)
      (exists_norm_frameDeriv_inv_le hu hb)).memLp_top
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))
  have key : ∀ {A'} (hA' : IsConnection I q A')
      (hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)),
      A' = gaugeTransform e (fun x => ((g.1 : M → ℍ[ℝ]) x)⁻¹) y.form → ∀ x,
      pathDeriv hP ht.out hA' hC hd hm' y.time (x.1, conjugateJets he hu hb ht.out x.2) =
        conjugateLp hu hb (y.linearisation hP hN hA₀ ht.out hC hd x) := by
    rintro _ hA' hm' rfl x
    exact pathDeriv_conjugateJets hu hb _ hA' hP hC hd ht.out _ hm' _ x
  intro v
  obtain ⟨v', rfl⟩ := hinv.bijective.2 v
  obtain ⟨x, rfl⟩ := h v'
  exact ⟨(x.1, conjugateJets he hu hb ht.out x.2), key _ _ hform (a x.1, x.2)⟩

/-- Solutions near `z` are carried to small zeros of the equation with gauge fixing. -/
theorem eventually_exists_isTranslate {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q z.form C₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → z.equation hP hN hA₀ ht.out hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    {N : Set (TwistedJets (twistForm q) imaginaryForms he)} (hN' : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ (g : nearGauge e q A₀), ∃ J ∈ N,
      z.equation hP hN hA₀ ht.out hC hd (y.time - z.time, J) = 0 ∧
      z.IsTranslate (y.time - z.time, J) (g • y) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN'
  filter_upwards [z.eventually_exists_smul hP hN hA₀ ht.out hC hd hχ hτ hgap hr hreg hε] with y
    ⟨g, w, J, hw, hJ, hy, h⟩
  refine ⟨g, J, hεN (mem_ball_zero_iff.2 hJ), h, (add_sub_cancel z.time y.time).symm, ?_⟩
  rw [hy, add_sub_cancel_left]
  exact hw

/-- **Solutions near `y`**, which are given by forms near `z`, are carried to small zeros of the
equation at `y`; their norms are at most proportional to the distances of the forms. -/
theorem IsTranslate.exists_transition {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q y.form C₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → y.equation hP hN hA₀ ht.out hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    {u₀ : Λ × TwistedJets (twistForm q) imaginaryForms he} {g : nearGauge e q A₀}
    (h : z.IsTranslate u₀ (g • y)) : ∃ K : ℝ≥0, ∀ᶠ u in 𝓝 u₀, ∀ y', z.IsTranslate u y' →
      ∃ (g' : nearGauge e q A₀) (J : TwistedJets (twistForm q) imaginaryForms he),
        ‖J‖ ≤ K * ‖u - u₀‖ ∧ y.equation hP hN hA₀ ht.out hC hd (y'.time - y.time, J) = 0 ∧
          y.IsTranslate (y'.time - y.time, J) (g' • y') := by
  obtain ⟨K, hK⟩ := y.exists_smul_norm_le hP hN hA₀ ht.out hC hd hχ hτ hgap hr hreg
  obtain ⟨ε, hε, hεK⟩ := EMetric.mem_nhds_iff.1 hK
  set L : ℝ≥0 := 1 + ‖formValue q he‖₊ + C
  refine ⟨K * L, ?_⟩
  have h1 : ContinuousAt (fun u => (L : ℝ≥0∞) * edist u u₀) u₀ :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.comp
      (continuous_id.edist continuous_const).continuousAt
  filter_upwards [h1.eventually_lt_const (u := ε) (by simpa using hε)] with u hu y' hy'
  have h2 : edist (g⁻¹ • y') y ≤ L * edist u u₀ := by
    rw [← edist_smul_left g, smul_inv_smul]
    exact hy'.edist_le hC h
  obtain ⟨g', w, J, hw, hJ, hy, h0⟩ := hεK (h2.trans_lt hu)
  refine ⟨g' * g⁻¹, J, ?_, h0, (add_sub_cancel y.time y'.time).symm, ?_⟩
  · have h3 := hJ.trans (mul_le_mul_right h2 _)
    rw [edist_eq_enorm_sub, ← mul_assoc, ← ENNReal.coe_mul, enorm_eq_nnnorm, enorm_eq_nnnorm] at h3
    exact_mod_cast h3
  · rw [mul_smul, hy, add_sub_cancel_left]
    exact hw

/-- **Solutions near a regular one are regular.** -/
theorem eventually_surjective_linearisation [CompleteSpace T] {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q z.form C₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → z.equation hP hN hA₀ ht.out hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hfred : (z.linearisation hP hN hA₀ ht.out hC hd ∘L .inr ℝ Λ _).IsFredholm)
    (h : Surjective (z.linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _))) :
    ∀ᶠ y in 𝓝 z, Surjective (y.linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _)) := by
  set D := pathDerivNear ht.out z.isSolution.isConnection hC hd hP
    (z.memLp_deformationPotential hN hA₀) z.time
  have h0 : z.linearisation hP hN hA₀ ht.out hC hd = D 0 :=
    z.isTranslate_zero.linearisation_eq hP hN hA₀ hC hd
  have h1 : (z.linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _)) ∘L .inr ℝ T _ =
      z.linearisation hP hN hA₀ ht.out hC hd ∘L .inr ℝ Λ _ := by
    ext x
    simp
  have h2 := eventually_surjective_of_isFredholm h (h1 ▸ hfred)
  rw [h0] at h2
  have h3 : Continuous fun x => D x ∘L a.prodMap (.id ℝ _) :=
    (continuous_pathDerivNear _ _ hC hd hP _ _).clm_comp continuous_const
  have h4 := h3.continuousAt.eventually h2
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at h4
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_prod_iff.1 h4
  have h5 : ∀ᶠ y : SolutionSpace he P A₀ in 𝓝 z, y.time - z.time ∈ N₁ :=
    (continuous_time.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa)
  filter_upwards [h5, eventually_exists_isTranslate hP hN hA₀ hC hd hχ hτ hgap hr hreg hN₂] with y
    hy ⟨g, J, hJ, _, hyJ⟩
  have h6 : Surjective (D (y.time - z.time, J) ∘L a.prodMap (.id ℝ _)) := hsub ⟨hy, hJ⟩
  have h7 : (g • y).linearisation hP hN hA₀ ht.out hC hd = D (y.time - z.time, J) :=
    hyJ.linearisation_eq hP hN hA₀ hC hd
  rw [← h7] at h6
  have h8 := surjective_linearisation_smul hP hN hA₀ hC hd a g⁻¹ h6
  rwa [inv_smul_smul] at h8

/-- **The equation with gauge fixing** has a derivative which is onto only at regular solutions. -/
theorem IsTranslate.surjective_linearisation {τ : M → ℝ} (hτ : IsExhaustion e τ) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q y.form C₀)
    (hfred : (y.linearisation hP hN hA₀ ht.out hC hd ∘L .inr ℝ Λ _).IsFredholm)
    {x : Λ × TwistedJets (twistForm q) imaginaryForms he} (hx : z.IsTranslate x y)
    (h : Surjective (fderiv ℝ (z.equation hP hN hA₀ ht.out hC hd) x ∘L a.prodMap (.id ℝ _))) :
    Surjective (y.linearisation hP hN hA₀ ht.out hC hd ∘L a.prodMap (.id ℝ _)) := by
  refine surjective_of_forall_inner_eq_zero hfred (fun J => ⟨(0, J), by simp⟩) fun w hw => ?_
  obtain ⟨N, hN'⟩ := id hN
  obtain ⟨K, hK⟩ := y.exists_norm_form_le hA₀
  have h1 : ∀ J, ⟪w, sliceDeriv (P y.time) ht.out y.isSolution.isConnection
      (y.memLp_deformationPotential hN hA₀) hC hd 0 J⟫ = 0 := fun J => by
    simpa [linearisation, pathDeriv] using hw (0, J)
  have h2 := ae_apply_zero_eq_zero ht.out y.isSolution.isConnection _ hC hd hτ hN' hK hgap
    y.isSolution h1
  obtain ⟨v, hv⟩ := h w
  have h3 := hw v
  rw [ContinuousLinearMap.comp_apply, hx.linearisation_eq hP hN hA₀ hC hd,
    ← inner_fderiv_pathMap _ _ _ _ _ _ _ h2] at h3
  rw [ContinuousLinearMap.comp_apply] at hv
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  nth_rw 2 [← hv]
  exact h3

end FurtherProofs.PropertyP.SolutionSpace
