/-
Solutions which lose energy in the limit lose charge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Bubbling

/-!
# The loss of charge

A family of approximate solutions of the perturbed equation of anti-self-duality loses energy near
finitely many points or far out on the ends.  If the perturbation vanishes off a set of finite
volume, then the limit has smaller charge.

## Main results

* `FurtherProofs.PropertyP.IsCut.setIntegral_energyDensity_le`: the energy which is cut off.
* `FurtherProofs.PropertyP.IsBubbleLimit.charge_add_le`: the charge of the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {τ : M → ℝ} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {A A' : Fin 4 → M → ℍ[ℝ]} {Z : Set M} {η : ℝ≥0∞}

omit [I.Boundaryless] [T2Space M] in
/-- The bound of the perturbation. -/
theorem Perturbation.sum_norm_le (P : Perturbation (I := I) e q) (hA : IsConnection I q A) (x : M) :
    ∑ i, ‖P.toFun A i x‖ ≤ P.bound := by
  have h := P.formSize_le x hA
  simp only [formSize, enorm_eq_nnnorm] at h
  exact_mod_cast h

/-- Finite sets have small neighbourhoods. -/
theorem exists_isOpen_frameVolume_lt [SigmaCompactSpace M] (he : IsLocalFrameOn I E₄ ∞ e univ)
    {S : Set M} (hS : S.Finite) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W, S ⊆ W ∧ IsOpen W ∧ frameVolume e W < ε := by
  have h0 : ∀ x, frameVolume e {x} = 0 := fun x => by
    obtain ⟨p, r, R, hp, rfl, -⟩ := exists_isFrameChart he x univ_mem one_pos
    have h1 := (hp.setLIntegral_image_le (measurableSet_singleton 0)
      (singleton_subset_iff.2 (mem_ball_self hp.pos)) (f := 1) measurable_one).1
    simpa using h1
  have h1 : frameVolume e S = 0 := by
    rw [← biUnion_of_singleton S]
    exact (measure_biUnion_null_iff hS.countable).2 fun x _ => h0 x
  have := Manifold.metrizableSpace I M
  have := isLocallyFiniteMeasure_frameVolume he
  exact S.exists_isOpen_lt_of_lt ε (h1 ▸ hε)

namespace IsCut

/-- The charge density off the set does not change. -/
theorem chargeDensity_eq (h : IsCut he P A A' Z η) (hA : IsConnection I q A) {x : M} (hx : x ∉ Z) :
    chargeDensity he A' x = chargeDensity he A x := by
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
  simp only [chargeDensity, h1, inner_conj hv]

/-- **The energy which is cut off**: it is bounded by the loss of charge. -/
theorem setIntegral_energyDensity_le (h : IsCut he P A A' Z η) (hη : η ≠ ⊤)
    (hA : IsConnection I q A) (hi : Integrable (energyDensity he A) (frameVolume e))
    (hi' : Integrable (energyDensity he A') (frameVolume e)) :
    ∫ x in Z, energyDensity he A x ∂frameVolume e ≤
      ∫ x in Z, ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 ∂frameVolume e +
        4 * Real.pi ^ 2 * (charge he A - charge he A') + 2 * η.toReal := by
  have hZ := h.isClosed.measurableSet
  have hc : ∀ {C : Fin 4 → M → ℍ[ℝ]}, IsConnection I q C →
      Integrable (energyDensity he C) (frameVolume e) →
      Integrable (chargeDensity he C) (frameVolume e) := fun hC hE =>
    hE.mono' hC.continuous_chargeDensity.aestronglyMeasurable
      (ae_of_all _ fun x => abs_chargeDensity_le he _ x)
  have h1 := integral_add_compl hZ (hc hA hi)
  have h2 := integral_add_compl hZ (hc h.isConnection hi')
  have h3 : ∫ x in Zᶜ, chargeDensity he A' x ∂frameVolume e =
      ∫ x in Zᶜ, chargeDensity he A x ∂frameVolume e :=
    setIntegral_congr_fun hZ.compl fun x hx => h.chargeDensity_eq hA hx
  have h4 : ∫ x in Z, chargeDensity he A' x ∂frameVolume e ≤ η.toReal := by
    refine (setIntegral_mono (hc h.isConnection hi').integrableOn hi'.integrableOn fun x =>
      (le_abs_self _).trans (abs_chargeDensity_le he A' x)).trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (energyDensity_nonneg he A'))
      hi'.integrableOn.aestronglyMeasurable]
    exact ENNReal.toReal_mono hη h.lintegral_le
  have h5 : ∀ C : Fin 4 → M → ℍ[ℝ], ∫ x, chargeDensity he C x ∂frameVolume e =
      2 * Real.pi ^ 2 * charge he C := fun C => by
    rw [charge]
    field_simp
  have h6 : ∫ x in Z, energyDensity he A x ∂frameVolume e =
      ∫ x in Z, ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 ∂frameVolume e +
        2 * ∫ x in Z, chargeDensity he A x ∂frameVolume e := by
    have h7 := ((hc hA hi).integrableOn (s := Z)).const_mul 2
    have h8 : IntegrableOn (fun x => ∑ i, ‖selfDualCurvature he A i x‖ ^ 2) Z (frameVolume e) := by
      refine (hi.integrableOn.sub h7).congr (ae_of_all _ fun x => ?_)
      rw [Pi.sub_apply, PropertyP.energyDensity_eq, add_sub_cancel_right]
    rw [← integral_const_mul, ← integral_add h8 h7]
    exact integral_congr_ae (ae_of_all _ fun x => PropertyP.energyDensity_eq he A x)
  rw [h5] at h1 h2
  linarith

end IsCut

variable [SigmaCompactSpace M]

/-- Connections near each other have the same charge. -/
theorem IsNear.charge_eq {B : Fin 4 → M → ℍ[ℝ]} (h : IsNear e A B) (hτ : IsExhaustion e τ)
    (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hi : Integrable (energyDensity he A) (frameVolume e))
    (hi' : Integrable (energyDensity he B) (frameVolume e)) : charge he A = charge he B := by
  have h1 : ∀ {p}, MemLp (toForm (A - B)) p (frameVolume e) → ∀ i,
      MemLp (fun x => B i x - A i x) p (frameVolume e) := fun hp i =>
    hp.mono ((hB i).1.continuous.sub (hA i).1.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_sub_rev _ _).trans_le (PiLp.norm_apply_le (toForm (A - B) x) i))
  exact charge_eq_of_memLp he hτ (fun i => (hA i).1) (fun i => (hA i).2.1) (fun i => (hB i).1)
    (fun i => (hB i).2.1) hi hi' (h1 h.memLp_two) (h1 h.memLp_four)

/-- The charge of a connection which is cut off. -/
theorem IsCutNear.charge_eq {B : Fin 4 → M → ℍ[ℝ]} {K : Set M} (h : IsCutNear he P A A' B Z K η)
    (hη : η ≠ ⊤) (ht : IsTwist e q) (hτ : IsExhaustion e τ) (hB : IsConnection I q B)
    (hi : Integrable (energyDensity he B) (frameVolume e)) : charge he A' = charge he B := by
  obtain ⟨g, hg, hgB⟩ := h.exists_isClose
  have hA' := h.isConnection.gaugeTransform ht he hg
  rw [← charge_gaugeTransform hg h.isConnection]
  exact (hgB.isNear hη hA' hB).charge_eq hτ hA' hB (h.integrable.congr (ae_of_all _ fun x =>
    (energyDensity_gaugeTransform hg h.isConnection x).symm)) hi

/-- Sets of finite volume have small volume far out. -/
theorem exists_measure_inter_lt {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : Set X}
    (hT : MeasurableSet T) (hT' : μ T ≠ ⊤) {τ : X → ℝ} (hτ : Measurable τ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ c, μ (T ∩ {x | c ≤ τ x}) < ε := by
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun c : ℝ => T ∩ {x | c ≤ τ x})
    (fun c => (hT.inter (measurableSet_le measurable_const hτ)).nullMeasurableSet)
    (fun c d hcd => inter_subset_inter_right T fun x hx => hcd.trans hx)
    ⟨0, ((measure_mono inter_subset_left).trans_lt hT'.lt_top).ne⟩
  have h2 : ⋂ c : ℝ, T ∩ {x | c ≤ τ x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (lt_add_one (τ x)).not_ge (mem_iInter.1 hx (τ x + 1)).2
  rw [h2, measure_empty] at h1
  exact (h1.eventually (gt_mem_nhds hε)).exists

/-- **The loss of charge.** -/
theorem IsBubbleLimit.charge_add_le {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}
    {S : Set M} {B : Fin 4 → M → ℍ[ℝ]} {ε₀ : ℝ} (hB : IsBubbleLimit he P τ 𝓑 ε₀ l A S B)
    (h : IsApproximateSolution he P τ ε₀ l A) (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    (hε₀ : ε₀ ∈ Ioc 0 (1 / 4)) (hP : frameVolume e P.support ≠ ⊤)
    (heq : ∃ t : ℝ, ∀ᶠ n in l, ∀ x, t < τ x → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    (hloss : ∀ Z, S ⊆ interior Z → IsCompact (interior Z)ᶜ → ∀ᶠ n in l, ENNReal.ofReal ε₀ <
      ∫⁻ y in Z, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e) :
    ∀ᶠ n in l, charge he B + ε₀ / (8 * Real.pi ^ 2) ≤ charge he (A n) := by
  set μ := frameVolume e
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨t₁, ht₁⟩ := heq
  -- near the points of concentration
  obtain ⟨Λ, V, hV, hVn⟩ : ∃ Λ : ℝ, ∃ V ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖selfDualCurvature he (A n) i y‖ ≤ Λ + ε₀ * √(energyDensity he (A n) y) := by
    choose Λ V hV hVn using h.exists_norm_le
    refine ⟨∑ x ∈ hB.finite.toFinset, |Λ x|, ⋃ x ∈ S, V x, mem_nhdsSet_iff_forall.2 fun x hx =>
      mem_of_superset (hV x) (subset_biUnion_of_mem hx), ?_⟩
    filter_upwards [(eventually_all_finite hB.finite).2 fun x _ => hVn x] with n hn y hy i
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    refine (hn x hx y hy i).trans (add_le_add_left ((le_abs_self _).trans ?_) _)
    exact Finset.single_le_sum (f := fun x => |Λ x|) (fun _ _ => abs_nonneg _)
      (hB.finite.mem_toFinset.2 hx)
  set δ : ℝ := ε₀ / (16 * (6 * Λ ^ 2 + P.bound ^ 2 + 1))
  have hδ : 0 < δ := by
    have := hε₀.1
    positivity
  obtain ⟨W, hSW, hWo, hWδ⟩ := exists_isOpen_frameVolume_lt he hB.finite
    (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨c, hc⟩ := exists_measure_inter_lt (measurableSet_toMeasurable μ P.support)
    ((measure_toMeasurable _).trans_ne hP) hτ.contMDiff.continuous.measurable
    (ENNReal.ofReal_pos.2 hδ)
  set T := toMeasurable μ P.support ∩ {x | c ≤ τ x}
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).inter
    (isClosed_le continuous_const hτ.contMDiff.continuous).measurableSet
  obtain ⟨t, hcut⟩ := hB.exists_isCutNear
  obtain ⟨K, Z, hK, hZ, hSZ, hZW, hn⟩ := hcut (ENNReal.ofReal (ε₀ / 32))
    (ENNReal.ofReal_pos.2 (by linarith [hε₀.1])) (V ∩ W)
    (inter_mem hV (hWo.mem_nhdsSet.2 hSW)) (max c (t₁ + 1))
  filter_upwards [hn, hloss Z hSZ hZ, hVn, ht₁, hC] with n ⟨A', hA', _⟩ hlt hVn heq hCn
  have hA := h.isConnection n
  have hi : Integrable (energyDensity he (A n)) μ := (lintegral_ofReal_ne_top_iff_integrable
    (hA.continuous_energyDensity (he := he)).aestronglyMeasurable
    (ae_of_all _ (energyDensity_nonneg he _))).1 (hCn.trans_lt ENNReal.coe_lt_top).ne
  have h1 := hA'.toIsCut.setIntegral_energyDensity_le ENNReal.ofReal_ne_top hA hi hA'.integrable
  rw [hA'.charge_eq ENNReal.ofReal_ne_top ht hτ hB.isSolution.isConnection
    hB.isSolution.integrable, ENNReal.toReal_ofReal (by linarith [hε₀.1])] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ (energyDensity_nonneg he _)), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε₀.1.le]
    at hlt
  -- the self-dual curvature
  have hg : ∀ {D : Set M} (a : ℝ), MeasurableSet D → μ D < ENNReal.ofReal δ →
      Integrable (D.indicator fun _ => a) μ := fun a hD hDδ =>
    (integrable_indicator_iff hD).2 (integrableOn_const (hDδ.trans ENNReal.ofReal_lt_top).ne)
  have hg' : ∀ {D : Set M} {a : ℝ}, 0 ≤ a → MeasurableSet D → μ D < ENNReal.ofReal δ →
      ∫ x, D.indicator (fun _ => a) x ∂μ ≤ a * δ := fun {D a} ha hD hDδ => by
    rw [integral_indicator_const a hD, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ.le hDδ.le) ha
  have h2 : ∫ x in Z, ∑ i, ‖selfDualCurvature he (A n) i x‖ ^ 2 ∂μ ≤
      6 * ε₀ ^ 2 * ∫ x in Z, energyDensity he (A n) x ∂μ +
        (6 * Λ ^ 2 * δ + P.bound ^ 2 * δ) := by
    have h6 := (hi.integrableOn (s := Z)).const_mul (6 * ε₀ ^ 2)
    have h7 := hg (6 * Λ ^ 2) hWo.measurableSet hWδ
    have h8 := hg ((P.bound : ℝ) ^ 2) hTm hc
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (h6.add (h7.integrableOn.add h8.integrableOn)) (ae_restrict_of_forall_mem
        hA'.isClosed.measurableSet fun x hx => ?_)).trans ?_
    · have h9 := energyDensity_nonneg he (A n) x
      have h10 : 0 ≤ W.indicator (fun _ => 6 * Λ ^ 2) x :=
        indicator_nonneg (fun _ _ => by positivity) x
      have h11 : 0 ≤ T.indicator (fun _ => (P.bound : ℝ) ^ 2) x :=
        indicator_nonneg (fun _ _ => by positivity) x
      simp only [Pi.add_apply]
      rcases hZW hx with ⟨hxV, hxW⟩ | hx
      · have h12 : ∀ i, ‖selfDualCurvature he (A n) i x‖ ^ 2 ≤
            2 * Λ ^ 2 + 2 * (ε₀ ^ 2 * energyDensity he (A n) x) := fun i => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (hVn x hxV i) 2).trans ?_
          nlinarith [sq_nonneg (Λ - ε₀ * √(energyDensity he (A n) x)), Real.sq_sqrt h9]
        rw [indicator_of_mem hxW, Fin.sum_univ_three]
        linarith [h12 0, h12 1, h12 2]
      · have hxc : c ≤ τ x := (le_max_left _ _).trans hx
        have hxt : t₁ + 1 ≤ τ x := (le_max_right _ _).trans hx
        have h12 : ∀ i, ‖selfDualCurvature he (A n) i x‖ = ‖P.toFun (A n) i x‖ := fun i => by
          rw [eq_neg_of_add_eq_zero_left (heq x (by linarith) i),
            norm_neg]
        simp only [h12]
        by_cases hxP : x ∈ P.support
        · rw [indicator_of_mem (show x ∈ T from ⟨subset_toMeasurable _ _ hxP, hxc⟩)]
          have h13 := (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            fun i _ => norm_nonneg (P.toFun (A n) i x)).trans
              (pow_le_pow_left₀ (by positivity) (P.sum_norm_le hA x) 2)
          nlinarith [mul_nonneg (sq_nonneg ε₀) h9]
        · have h13 : ∑ i, ‖P.toFun (A n) i x‖ ^ 2 = 0 := by simp [P.eq_zero _ hxP]
          rw [h13]
          positivity
    · rw [integral_add' h6 (h7.integrableOn.add h8.integrableOn), integral_const_mul,
        integral_add' h7.integrableOn h8.integrableOn]
      refine add_le_add le_rfl (add_le_add ((setIntegral_le_integral h7 ?_).trans
        (hg' (by positivity) hWo.measurableSet hWδ)) ((setIntegral_le_integral h8 ?_).trans
        (hg' (by positivity) hTm hc)))
      all_goals exact ae_of_all _ fun x => indicator_nonneg (fun _ _ => by positivity) x
  have h3 : 6 * Λ ^ 2 * δ + P.bound ^ 2 * δ ≤ ε₀ / 16 := by
    have h6 : (6 * Λ ^ 2 + P.bound ^ 2 + 1) * δ = ε₀ / 16 := by
      have : 0 < 6 * Λ ^ 2 + P.bound ^ 2 + 1 := by positivity
      simp only [δ]
      field_simp
    linarith
  have h4 : 6 * ε₀ ^ 2 ≤ 3 / 8 := by nlinarith [hε₀.1, hε₀.2]
  have h5 : ε₀ / (8 * Real.pi ^ 2) * (4 * Real.pi ^ 2) = ε₀ / 2 := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (hε₀.1.le.trans hlt.le), Real.pi_pos]

end FurtherProofs.PropertyP
