/-
Limits of solutions with held ends and with conditions at points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldPoints
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.LineQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.QuietSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FiniteInsertions

/-!
# Limits of solutions with held ends

On the product of the line with a closed three-manifold let both ends be held, and let the
perturbations tend to zero.  Then solutions with conditions at points converge to a solution of the
equation without perturbation, modulo gauge transformations.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.tendsto_selfDualForm`: the self-dual curvature.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_limit`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The means of a bounded function with large exponents. -/
theorem eLpNorm_le_rpow_of_enorm_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {F : X → V} {b : ℝ≥0} (hb : ∀ x, ‖F x‖ₑ ≤ b) {D : ℝ≥0∞}
    (hD : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ ≤ D) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm F p μ ≤ (b ^ (p.toReal - 2) * D) ^ (1 / p.toReal) := by
  have hp2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (two_pos.trans_le hp).ne' hp']
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono fun x => ?_).trans ((lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)).trans_le
      (mul_le_mul_right hD _))
  have h1 : ‖F x‖ₑ ^ p.toReal = ‖F x‖ₑ ^ (p.toReal - 2) * ‖F x‖ₑ ^ 2 := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) two_pos.le,
      sub_add_cancel]
  rw [h1]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (hb x) (by linarith)) _

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ρ ρ' : ℝ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Form N} {c d : ℝ} {ν : Type*} {κ : ν → ℝ}

omit [T2Space N] [Fintype G] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **The self-dual curvature tends to zero** if the perturbations are bounded in the square mean at
both ends. -/
theorem IsProductPart.tendsto_selfDualForm (h : IsProductPart G f.toFun e univ τ R j)
    {l : Filter ν} (hκ : Tendsto κ l (𝓝 0)) {A : ν → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ n, IsSolution he (κ n • P) (A n)) {a : ℝ} {D₁ D₂ : ℝ≥0}
    (h₁ : ∀ᶠ n in l, ∫⁻ x in {x | a < τ x}, ‖selfDualForm (P.toFun (A n)) x‖ₑ ^ 2
      ∂frameVolume e ≤ D₁)
    (h₂ : ∀ᶠ n in l, ∫⁻ x in {x | a < -τ x}, ‖selfDualForm (P.toFun (A n)) x‖ₑ ^ 2
      ∂frameVolume e ≤ D₂) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    Tendsto (fun n => eLpNorm (selfDualForm (selfDualCurvature he (A n))) p (frameVolume e)) l
      (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have hp2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hτ := h.contMDiff_time.continuous.measurable
  have hb : ∀ n x, ‖selfDualForm (P.toFun (A n)) x‖ₑ ≤ P.bound := fun n x =>
    (enorm_selfDualForm_le _ x).trans (P.formSize_le x (hA n).isConnection)
  set V := frameVolume e (τ ⁻¹' Icc (-a) a) with hV
  have hV' : V ≠ ⊤ := by
    rw [hV, h.frameVolume_preimage f.isFrame he hτ measurableSet_Icc (subset_univ _),
      Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hD : ∀ᶠ n in l, ∫⁻ x, ‖selfDualForm (P.toFun (A n)) x‖ₑ ^ 2 ∂frameVolume e ≤
      P.bound ^ 2 * V + D₁ + D₂ := by
    filter_upwards [h₁, h₂] with n h1 h2
    have h3 : (univ : Set M) ⊆ (τ ⁻¹' Icc (-a) a ∪ {x | a < τ x}) ∪ {x | a < -τ x} := fun x _ => by
      rcases lt_or_ge a (τ x) with h3 | h3
      · exact .inl (.inr h3)
      rcases lt_or_ge a (-τ x) with h4 | h4
      · exact .inr h4
      · exact .inl (.inl ⟨by linarith, h3⟩)
    rw [← setLIntegral_univ]
    refine (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans (add_le_add
      ((lintegral_union_le _ _ _).trans (add_le_add ?_ h1)) h2))
    refine (lintegral_mono fun x => pow_le_pow_left' (hb n x) 2).trans_eq ?_
    rw [setLIntegral_const]
  set Λ : ℝ≥0∞ := (P.bound ^ (p.toReal - 2) * (P.bound ^ 2 * V + D₁ + D₂)) ^ (1 / p.toReal) with hΛ
  have hΛ' : Λ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) (by finiteness))
  have h1 : Tendsto (fun n => ‖-κ n‖ₑ * Λ) l (𝓝 0) := by
    have h2 : Tendsto (fun n => ‖-κ n‖ₑ) l (𝓝 0) :=
      (continuous_enorm.tendsto' _ _ (by simp)).comp hκ.neg
    have h3 := ENNReal.Tendsto.mul_const h2 (.inr hΛ')
    rwa [zero_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => zero_le) (hD.mono fun n hn => ?_)
  have h2 : selfDualForm (selfDualCurvature he (A n)) =
      (-κ n) • selfDualForm (P.toFun (A n)) := by
    funext x
    rw [Pi.smul_apply, ← selfDualForm_smul]
    refine congrArg (WithLp.toLp 2) (congrArg (Fin.cons 0) (funext fun i => ?_))
    have h3 := (hA n).selfDualCurvature_add i x
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h3
  rw [h2, eLpNorm_const_smul]
  exact mul_le_mul_right (eLpNorm_le_rpow_of_enorm_le (hb n) hn hp hp') _

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [Fintype G] in
/-- The limits of connections modulo gauge transformations may be transformed. -/
theorem ConvergesOn.gaugeTransform (ht : IsTwist e q) {l : Filter ν} {A : ν → Fin 4 → M → ℍ[ℝ]}
    {B : Fin 4 → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) :
    ConvergesOn e q l A (PropertyP.gaugeTransform e u B) O := fun L hL hLc ε hε => by
  have hut := isTwisted_of_mem_gaugeGroup ht hu
  filter_upwards [h L hL hLc ε hε] with n ⟨f, hf, hfL⟩
  refine ⟨f * u, fun g x => ?_, fun x hx => ?_⟩
  · simp only [Pi.mul_apply, hf g x, hut g x, mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero g)]
  · obtain ⟨h1, h2, h3⟩ := hfL x hx
    refine ⟨contMDiffAt_mul h1 (hu.1 x), by simp [h2, hu.2.1 x], fun i => ?_⟩
    rw [gaugeTransform_mul_apply (h1.mdifferentiableAt (by simp)) (hu.1.mdifferentiable (by simp) x)
      (norm_ne_zero_iff.1 (by simp [h2]))]
    refine le_of_eq_of_le ?_ (h3 i)
    generalize PropertyP.gaugeTransform e f (A n) = A'
    rw [PropertyP.gaugeTransform, PropertyP.gaugeTransform, add_sub_add_right_eq_sub, ← sub_mul,
      ← mul_sub, norm_mul, norm_mul, norm_inv, hu.2.1 x, inv_one, one_mul, mul_one]

variable {ι K Φ : Type*} [Fintype K] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι K Φ} [ConnectedSpace N] (h : IsProductPart G f.toFun e univ τ R j)
  (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
  (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
  (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
  (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
  (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
  (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
  (hA₀ : IsConnection I q A₀) (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
  (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
  (hcG : charge he A₀ < Nat.card G) (hC : C.IsAdmissible (0 : Perturbation (I := I) e q))
  (hL : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
  (hR : ∀ i, ∀ x ∈ C.region i, |τ x| < c - 3)
  (hno : ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
    ∀ t, IsConstantAt R' j' X γ' t) → ∀ x, (∀ i, x i ∈ C.domain i) → C.value q X x ≠ 0)
include h hE h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hA₀b hi hcd hcG hC hL hR hno

/-- **Limits of solutions with held ends** and with conditions at points, which do not hold for the
constant connections of the ends.  It is enough that the conditions hold in the limit. -/
theorem IsHeldEnd.exists_limit {l : Ultrafilter ν} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ l (𝓝 0))
    {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, A n ∈ solutionsNear he (κ n • P) A₀) {x : ν → ι → M}
    (hx : ∀ n i, x n i ∈ C.domain i ∧ C.place i (x n i) = 0)
    (h0 : Tendsto (fun n => C.value q (A n) (x n)) l (𝓝 0)) :
    ∃ w ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀,
      (∀ i, Tendsto (fun n => x n i) l (𝓝 (w.2 i))) ∧ ConvergesOn e q l A w.1 univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, ∃ L, IsClose e L (gaugeTransform e g (A n)) w.1 ε := by
  have hc1 := h.contMDiff_time.continuous
  have hfam := hC.isFamily (Λ := ℝ) 0
  set L : ι → Set M := fun i => {x | x ∈ C.domain i ∧ C.place i x = 0}
  have hpath : ∀ i k, ∀ x ∈ L i, x ∈ tsupport (C.weight i k) → ∀ s ∈ Icc (0 : ℝ) 1,
      |τ ((C.path i k).point (s, x))| < c - 3 := fun i k x hx hk s hs =>
    hR i _ (hC.point_mem i k (hC.domain_subset i hx.1) hk s hs)
  -- the ends
  obtain ⟨σ, hσ, hσT, hσt, hσG⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff f.isFrame he hσ hσG hσt
  have : PreconnectedSpace (MulAction.orbitRel.Quotient G M) :=
    have := h.preconnectedSpace
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  have hO : ∀ x : M, HasOuterExtension I q x := by
    obtain ⟨j₁, h₁, -⟩ := h.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
    exact h₁.isProductEnd.hasOuterExtension hc1 ht
  have h2 : IsProductPart G f.toFun e univ (fun x => - -τ x) R j := by
    simpa only [neg_neg] using h
  have hs1 : ∀ θ > 0, ∃ T ≥ -c, ∀ᶠ n in (l : Filter ν), ∀ b ≥ T,
      ∫ t in T..b, timeEnergy f (productForm R j (A n)) t ≤ θ := fun θ hθ =>
    hE.exists_timeEnergy_le h ht ht' h' hE' ht'' hd hl hc hl' hc' hA₀ hi hcd hκ0 hκ hA hfam hL
      (fun i k x hx hk s hs => (abs_lt.1 (hpath i k x hx hk s hs)).2)
      (fun X hX hXc x hx => hno X hX (.inr hXc) x fun i => (hx i).1) hx h0 hθ
  have hs2 : ∀ θ > 0, ∃ T ≥ -c, ∀ᶠ n in (l : Filter ν), ∀ b ≥ T,
      ∫ t in T..b, timeEnergy f' (productForm R' j' (A n)) t ≤ θ := fun θ hθ =>
    hE'.exists_timeEnergy_le h' ht ht'' h2 hE ht' hd hl' hc' hl hc hA₀ hi hcd hκ0 hκ hA hfam hL
      (fun i k x hx hk s hs => neg_lt.1 (abs_lt.1 (hpath i k x hx hk s hs)).1)
      (fun X hX hXc x hx => hno X hX (.inl hXc) x fun i => (hx i).1) hx h0 hθ
  have hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in (l : Filter ν),
      IsQuiet he q σ {A₀} (A n) t δ := fun δ hδ => by
    obtain ⟨t₁, h3⟩ := hE.exists_isQuiet h ht ht' hd hl hc hA₀ hκ0 hκ hA hs1 (half_pos hδ)
    obtain ⟨t₂, h4⟩ := hE'.exists_isQuiet h' ht ht'' hd hl' hc' hA₀ hκ0 hκ hA hs2 (half_pos hδ)
    refine ⟨max 1 (max t₁ t₂), (h3.and h4).mono fun n hn => ?_⟩
    have h5 := hσt.isQuiet_singleton (hc1.sub continuous_const) (hc1.neg.sub continuous_const)
      hσ.contMDiff.continuous (fun g x => by rw [h.time_smul_line]) (le_max_left 1 (max t₁ t₂))
      (hn.1.of_lt fun x hx => by linarith [(le_max_left t₁ t₂).trans (le_max_right 1 _)])
      (hn.2.of_lt fun x hx => by linarith [(le_max_right t₁ t₂).trans (le_max_right 1 _)])
    rwa [add_halves] at h5
  have hgap := hσt.exists_hasGap h h' f.isFrame f'.isFrame he ht ht' ht'' hσ hσG hE.isConnection
    hE'.isConnection hγ hγ' hE.eventually_isConstantAt hE'.eventually_isConstantAt
  -- the self-dual curvature
  have herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A n))) p (frameVolume e)) l (𝓝 0) := fun p hp => by
    obtain ⟨a₁, h3⟩ := hE.exists_lintegral_le h ht ht' hd hl hc hA₀ hκ0 hκ hA hs1
    obtain ⟨a₂, h4⟩ := hE'.exists_lintegral_le h' ht ht'' hd hl' hc' hA₀ hκ0 hκ hA hs2
    obtain ⟨D₁, h3⟩ := h3 _ (le_max_left a₁ a₂)
    obtain ⟨D₂, h4⟩ := h4 _ (le_max_right a₁ a₂)
    refine h.tendsto_selfDualForm hκ (fun n => (hA n).1) h3 h4 ?_ (one_le_and_ne_top hp).2
    rcases hp with rfl | rfl
    · exact le_rfl
    · exact (ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 (by norm_num)
  have hb : ∀ᶠ n in (l : Filter ν), ∀ y i, ‖selfDualCurvature he (A n) i y‖ ≤ P.bound := by
    filter_upwards [hκ.eventually_le_const one_pos] with n hn y i
    have h3 : selfDualCurvature he (A n) i y = -(κ n • P.toFun (A n) i y) :=
      eq_neg_of_add_eq_zero_left ((hA n).1.selfDualCurvature_add i y)
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg (hκ0 n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans ((PiLp.norm_apply_le
      (selfDualForm (P.toFun (A n)) y) i.succ).trans
        (P.norm_selfDualForm_le (hA n).1.isConnection y))
  obtain ⟨B, hB, hBb, hBc, hconv⟩ := exists_isSolution_of_isQuiet ht hχ hσ hσG hσT hO
    (finite_singleton A₀) (fun B hB i => by rw [hB]; exact (hA₀ i).1.continuous)
    (fun B hB => by rwa [hB]) hgap (fun n => (hA n).1.isConnection)
    (fun n => (hA n).2.exists_norm_le_of_bounded hA₀b) (fun n => (hA n).1.integrable) hb herr hcG
    (.of_forall fun n => ((hA n).2.charge_eq hσ (hA n).1.isConnection hA₀ (hA n).1.integrable
      hi).le) hquiet
  -- a transform of the limit is near the given connection
  obtain ⟨L₁, -, hL₁⟩ := hBc 1 one_pos
  obtain ⟨n, g, hg, hgB⟩ := hL₁.exists
  have hgA := (hA n).1.isConnection.gaugeTransform ht he hg
  obtain ⟨u, hu, huA⟩ : IsGaugeEquivalent e q (gaugeTransform e g A₀) A₀ :=
    IsGaugeEquivalent.symm ⟨g, hg, rfl⟩
  have hnear : IsNear e (gaugeTransform e u B) A₀ := by
    have h3 := ((hgB.isNear ENNReal.one_ne_top hgA hB.isConnection).symm.trans
      ((hA n).2.gaugeTransform hg)).gaugeTransform hu
    rwa [huA] at h3
  choose y hy hlim using fun i => (hL i).ultrafilter_le_nhds (l.map fun n => x n i)
    (tendsto_principal (f := fun n => x n i).2 (.of_forall fun n => hx n i))
  have hy0 : C.value q B y = 0 := hconv.value_eq_zero he isOpen_univ ht.norm_eq_one
    (fun n => (hA n).1.isConnection) hB.isConnection hfam hlim (fun _ _ _ _ _ => mem_univ _) h0
  refine ⟨(gaugeTransform e u B, y), ⟨⟨hB.gaugeTransform hu ht, hnear⟩, fun i => (hy i).1,
    hfam.value_gaugeTransform_eq_zero ht he hB.isConnection hu (z := 0) hy0⟩, hlim,
    hconv.gaugeTransform ht hu, fun ε hε => ?_⟩
  obtain ⟨L₂, -, hL₂⟩ := hBc ε hε
  refine hL₂.mono fun n ⟨g, hg, hgB⟩ => ⟨g * u, mul_mem hg hu, L₂, ?_⟩
  rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg)]
  exact hgB.gaugeTransform hu.2.1

/-- **Solutions for small perturbations** are close to solutions of the equation without
perturbation: the pairs `(A k, x k)` are all of these, up to gauge transformations. -/
theorem IsHeldEnd.exists_forall_near [Fintype ι] {α : Type*} {A : α → Fin 4 → M → ℍ[ℝ]}
    {x : α → ι → M} (hall : ∀ w ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀,
      ∃ k, IsGaugeEquivalent e q w.1 (A k) ∧ w.2 = x k) {r : ℝ≥0} (hr : 0 < r) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Icc 0 κ₀, ∀ z ∈ insertionsNear he (κ • P) C A₀, ∃ k B,
      ∃ v : ι → ℍ[ℝ], IsGaugeEquivalent e q z.1 B ∧ ‖v‖ ≤ r ∧
        (z.2 = fun i => frameShift e (x k i) (v i)) ∧
        eLpNorm (toForm (B - A k)) 2 (frameVolume e) ≤ r ∧
        eLpNorm (toForm (B - A k)) 4 (frameVolume e) ≤ r := by
  by_contra! hno'
  choose κ hκ z hz hno' using fun n : ℕ => hno' (1 / (n + 1)) (by positivity)
  have hκ' : Tendsto κ (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun n => (hκ n).1) (fun n => (hκ n).2)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left (Nat.hyperfilter_le_atTop)
  obtain ⟨w, hw, hlim, -, hclose⟩ := hE.exists_limit h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ'
    hA₀ hA₀b hi hcd hcG hC hL hR hno (fun n => (hκ n).1) hκ' (fun n => (hz n).1) (fun n i =>
      ⟨(hz n).2.1 i, congrArg Prod.snd (congrFun (hz n).2.2 i)⟩)
    (tendsto_const_nhds.congr fun n => (hz n).2.2.symm)
  obtain ⟨k, ⟨u, hu, huA⟩, hx⟩ := hall w hw
  have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, ∃ v ∈ Metric.ball (0 : ℍ[ℝ]) r,
      frameShift e (x k i) v = (z n).2 i := eventually_all.2 fun i => by
    rw [← hx]
    exact (hlim i).eventually (eventually_exists_frameShift_eq he _
      (Metric.ball_mem_nhds 0 (NNReal.coe_pos.2 hr)))
  obtain ⟨n, hn, g, hg, L, hgw⟩ := (h1.and (hclose r (ENNReal.coe_pos.2 hr))).exists
  choose v hv hvz using hn
  have h2 := hgw.gaugeTransform hu.2.1
  rw [huA, ← gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg)] at h2
  exact (hno' n k _ v ⟨g * u, mul_mem hg hu, rfl⟩ ((pi_norm_le_iff_of_nonneg r.coe_nonneg).2
    fun i => (mem_ball_zero_iff.1 (hv i)).le) (funext fun i => (hvz i).symm)
      (h2.eLpNorm_le 2 (by simp))).not_ge (h2.eLpNorm_le 4 (by simp))

end FurtherProofs.PropertyP
