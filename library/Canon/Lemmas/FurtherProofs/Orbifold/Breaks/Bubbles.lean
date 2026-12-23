/-
The points at which the energy of solutions on a four-orbifold concentrates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.BubbleCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Holes

/-!
# Bubbles of solutions for parameters which converge

Connections over a four-orbifold with cylindrical ends, each on another bundle, are near each point
solutions of the equations of a family on one bundle `F`, for parameters which converge.  If their
energy is bounded up to later and later times, it concentrates at finitely many points only.  Off
the perturbation it can be removed there.  Near these points the connections have some charge.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.finite_setOf_not_areCalmAt`: the points.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_nhdsSet_le_charge`: the charge.
* `FurtherProofs.Orbifold.Family.IsAdapted.canBeFilled`: energy which can be removed.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {Z : Λ → (M → FormSpace) → Φ} {l₀ : Λ} {ι : Type*} {C : Set M} {ν : ℕ}

/-- **Solutions near a point**, for parameters which converge: if little of their energy counts on
the ends, they have little energy for the metric of the limit. -/
private theorem exists_forall_lintegral_le {l : Filter ι} {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1)
    {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀)
    {a : ι → Λ} (ha : Tendsto a l (𝓝 l₀)) {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧
      ∀ {A : ι → M → FormSpace} {x : M}, (∀ n, F.IsConnection (A n)) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, (P.problem Z).equation (a n, A n) y = 0) →
      ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ U ⊆ V, MeasurableSet U →
        ∫⁻ y in U, F.endDensity W.time (A n) y ∂T.volume ≤ ENNReal.ofReal η →
          ∫⁻ y in U, ENNReal.ofReal ((F.stretch (P.metric l₀)).energyDensity
            ((P.metric l₀).components (A n)) y) ∂(T.stretch (P.metric l₀)).volume ≤
              ENNReal.ofReal δ := by
  obtain ⟨c, hc⟩ := W.exists_endDensity_stretch_le P.isSmoothFamily_metric l₀ hR hG
  obtain ⟨b, hb⟩ := P.exists_sum_selfDualCurvature_le (C := Z) l₀ 0
  obtain ⟨v, -, hv, -⟩ :=
    (P.metric l₀).exists_volume_le P.isCompact_core fun _ => P.metric_eq_one l₀
  set k : ℝ≥0 := v * (6 * c) with hk
  refine ⟨δ / 2 / (k + 1), by positivity, fun {A x} hA h0 => ?_⟩
  obtain ⟨s, V₁, hV₁, h1⟩ := Family.exists_norm_selfDualCurvature_le hQ ha hA (b := 0)
    (h0.imp fun V hV => ⟨hV.1, hV.2.mono fun n hn y hy => (norm_eq_zero.2 (hn y hy)).le⟩)
      (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨V₀, hV₀, h0⟩ := h0
  set K : ℝ≥0∞ := 6 * (c * b) + ENNReal.ofReal (24 * s ^ 2)
  obtain ⟨V₂, hV₂, h2⟩ := T.exists_volume_le x (ε := ENNReal.ofReal (δ / 2) / (v * K + 1))
    (ENNReal.div_pos (ENNReal.ofReal_pos.2 (half_pos hδ)).ne' (by finiteness))
  refine ⟨V₀ ∩ V₁ ∩ V₂, inter_mem (inter_mem hV₀ hV₁) hV₂, ?_⟩
  filter_upwards [ha.eventually hc, ha.eventually hb, h1, h0] with n h3 h4 h5 h6 U hU hUm hη
  have h7 (y : M) (hy : y ∈ U) : ENNReal.ofReal ((F.stretch (P.metric l₀)).energyDensity
      ((P.metric l₀).components (A n)) y) ≤ (6 * c : ℝ≥0) * F.endDensity W.time (A n) y + K := by
    refine (energyDensity_le_of_norm_le (τ := (W.stretch hR hG).time) (by norm_num) le_rfl
      (h5 y (hU hy).1.2)).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl (h3 (A n) b y ((hA n).1.isSmoothAt y) fun _ =>
      h4 (A n) (hA n) y (norm_eq_zero.2 (h6 y (hU hy).1.1)).le)) le_rfl).trans_eq ?_
    push_cast
    ring
  calc _ ≤ ∫⁻ y in U, ((6 * c : ℝ≥0) * F.endDensity W.time (A n) y + K)
          ∂(v : ℝ≥0∞) • T.volume :=
        (setLIntegral_mono' hUm h7).trans (lintegral_mono' (Measure.restrict_mono subset_rfl hv)
          le_rfl)
    _ = k * ∫⁻ y in U, F.endDensity W.time (A n) y ∂T.volume + v * K * T.volume U := by
        rw [Measure.restrict_smul, lintegral_smul_measure, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, setLIntegral_const, smul_eq_mul, mul_add, hk]
        push_cast
        ring
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        refine add_le_add ((mul_le_mul' le_rfl hη).trans ?_) ((mul_le_mul' le_self_add
          ((measure_mono (hU.trans inter_subset_right)).trans h2)).trans ENNReal.mul_div_le)
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul k.coe_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right (half_pos hδ).le
          ((div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one))
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

variable {T' : ι → MetricFrame I M 4} {F' : ∀ n, QuaternionBundle (T' n)} {l : Ultrafilter ι}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ}

/-- **Energy concentrates at finitely many points.** -/
theorem Family.IsAdapted.finite_setOf_not_areCalmAt (hM : HasIndexStep ν I M) (hP : P.IsAdapted W)
    (hT : ∀ n, (T' n).volume = T.volume) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (ht : Tendsto t l atTop) (hE : ∃ b : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x ≤ t n}, (F' n).endDensity W.time (z n).2 x ∂(T' n).volume ≤ b)
    (hz : ∀ x, ∃ A : ι → M → FormSpace, (∀ n, F.IsConnection (A n)) ∧ ∃ U ∈ 𝓝 x, ∀ᶠ n in l,
      ∀ y ∈ U, (F' n).HasSameCurvature F (z n).2 (A n) y ∧
        (P.problem Z).equation ((z n).1, A n) y = 0) :
    {x | ¬AreCalmAt F' l (fun n => (z n).2) x}.Finite ∧
      ∀ x, ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V \ V', ENNReal.ofReal ((F' n).energyDensity (z n).2 y) ∂(T' n).volume ≤
          ENNReal.ofReal δ := by
  have := secondCountableTopology_quotient I M
  have hτ := W.isEndSystem.contMDiff.continuous
  set G := P.metric l₀
  have hG1 (x : M) (hx : x ∉ P.core) : G.toFun x = 1 := P.metric_eq_one l₀ hx
  obtain ⟨R, hR, hG, Q, -, -, hQ, -⟩ := hP.exists_perturbation l₀ isCompact_empty
  obtain ⟨b, hb⟩ := hE
  choose A hA U hU hn using hz
  set μ : ι → Measure M := fun n => (T.volume.restrict {x | W.time x ≤ t n}).withDensity
    ((F' n).endDensity W.time (z n).2) with hμ
  have hμb : ∀ᶠ n in l, μ n univ ≤ b := by
    filter_upwards [hb] with n hn
    rwa [hμ, withDensity_apply _ .univ, Measure.restrict_univ, ← hT n]
  have key {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ S ⊆ V,
      MeasurableSet S → μ n S ≤ ENNReal.ofReal η →
        ∫⁻ y in S, ENNReal.ofReal ((F.stretch G).energyDensity (G.components (A x n)) y)
          ∂(T.stretch G).volume ≤ ENNReal.ofReal δ := by
    obtain ⟨η, hη, h1⟩ := exists_forall_lintegral_le hR hG hQ hl hδ
    refine ⟨η, hη, fun x => ?_⟩
    obtain ⟨V, hV, h2⟩ := h1 (hA x) ⟨U x, hU x, (hn x).mono fun n hn y hy => (hn y hy).2⟩
    refine ⟨V ∩ U x ∩ {y | W.time y < W.time x + 1}, inter_mem (inter_mem hV (hU x))
      ((isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (W.time x))), ?_⟩
    filter_upwards [h2, hn x, ht.eventually_ge_atTop (W.time x + 1)] with n h3 h4 h5 S hS hSm h6
    have h7 : S ⊆ {y | W.time y ≤ t n} := fun y hy => (le_of_lt (hS hy).2).trans h5
    rw [hμ, withDensity_apply _ hSm, Measure.restrict_restrict hSm, inter_eq_left.2 h7] at h6
    exact h3 S (fun y hy => (hS hy).1.1) hSm ((setLIntegral_congr_fun hSm fun y hy =>
      ((h4 y (hS hy).1.2).1.endDensity_eq W.time).symm).trans_le h6)
  refine ⟨?_, fun x δ hδ => ?_⟩
  · obtain ⟨ε₁, hε₁, h1⟩ := (F.stretch G).exists_forall_energy_le hM
    obtain ⟨η, hη, h2⟩ := key hε₁
    refine (PropertyP.finite_concentration hμb (ENNReal.ofReal_pos.2 hη)).subset
      fun x hx V hV h3 => hx ?_
    obtain ⟨V', hV', h4⟩ := h2 x
    refine (areCalmAt_iff hT (hU x) ((hn x).mono fun n hn y hy => (hn y hy).1.energyDensity_eq)).2
      ((isCalmAt_stretch_iff (hA x) P.isCompact_core hG1).1
        (h1 (fun n => (F.isConnection_components G).2 (hA x n)) ⟨interior (V ∩ V'),
          interior_mem_nhds.2 (inter_mem hV hV'), (h3.and h4).mono fun n hn => hn.2 _
            (interior_subset.trans inter_subset_right) isOpen_interior.measurableSet
              ((measure_mono (interior_subset.trans inter_subset_left)).trans hn.1)⟩
          (Family.exists_norm_selfDualCurvature_le hQ hl (hA x) (b := 0) ⟨U x, hU x, (hn x).mono
            fun n hn y hy => (norm_eq_zero.2 (hn y hy).2).le⟩ hε₁)))
  · obtain ⟨c, hc, V₀, hV₀, h1⟩ := F.exists_lintegral_energyDensity_le P.isCompact_core hG1 x
    obtain ⟨η, hη, h2⟩ := key (δ := δ / c) (by positivity)
    obtain ⟨V₁, hV₁, h3⟩ := PropertyP.exists_nhds_forall_measure_sdiff_le hμb x
      (ENNReal.ofReal_pos.2 hη)
    obtain ⟨V₂, hV₂, h4⟩ := h2 x
    refine ⟨interior (V₀ ∩ V₁ ∩ (V₂ ∩ U x)), interior_mem_nhds.2 (inter_mem (inter_mem hV₀ hV₁)
      (inter_mem hV₂ (hU x))), fun V' hV' => ?_⟩
    have hm : MeasurableSet (interior (V₀ ∩ V₁ ∩ (V₂ ∩ U x)) \ interior V') :=
      isOpen_interior.measurableSet.diff isOpen_interior.measurableSet
    have hV {y : M} (hy : y ∈ interior (V₀ ∩ V₁ ∩ (V₂ ∩ U x)) \ interior V') :=
      interior_subset hy.1
    filter_upwards [h3 _ (interior_mem_nhds.2 hV'), h4, hn x] with n h5 h6 h7
    rw [hT]
    refine (lintegral_mono_set (sdiff_subset_sdiff_right interior_subset)).trans
      ((setLIntegral_congr_fun hm fun y hy => congrArg ENNReal.ofReal
        (h7 y (hV hy).2.2).1.energyDensity_eq).trans_le
          ((h1 _ (fun y hy => (hV hy).1.1) hm _ (hA x n)).2.trans ((mul_le_mul' le_rfl
            (h6 _ (fun y hy => (hV hy).2.1) hm ((measure_mono (t := V₁ \ interior V') fun y hy =>
              ⟨(hV hy).1.2, hy.2⟩).trans h5))).trans_eq ?_)))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
      mul_div_cancel₀ _ (by positivity)]

section Sequence

variable {a : ι → Λ} {A : ι → M → FormSpace} {S : Set M}

/-- **The charge of solutions near finitely many points**, if energy concentrates at one of them. -/
theorem Family.IsAdapted.exists_nhdsSet_le_charge (hM : HasIndexStep ν I M) (hP : P.IsAdapted W)
    (ha : Tendsto a l (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n)) (hS : S.Finite)
    (h0 : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, (P.problem Z).equation (a n, A n) y = 0)
    {x : M} (hx : x ∈ S) (hxA : ¬F.IsCalmAt l A x) : ∃ c : ℝ, 0 < c ∧ ∃ V₀ ∈ 𝓝ˢ S, ∀ V ∈ 𝓝ˢ S,
      V ⊆ V₀ → MeasurableSet V → ∀ᶠ n in l, c ≤ ∫ y in V, F.chargeDensity (A n) y ∂T.volume := by
  set G := P.metric l₀
  obtain ⟨R, hR, hG, Q, -, -, hQ, -⟩ := hP.exists_perturbation l₀ isCompact_empty
  obtain ⟨ε₁, hε₁, h1⟩ := (F.stretch G).exists_forall_energy_le hM
  have hA' (n : ι) := (F.isConnection_components G).2 (hA n)
  have hΛ {x : M} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ) := Family.exists_norm_selfDualCurvature_le hQ
    ha hA (b := 0) ((h0 x hx).imp fun V hV => ⟨hV.1, hV.2.mono fun n hn y hy =>
      (norm_eq_zero.2 (hn y hy)).le⟩) hδ
  obtain ⟨V₀, hV₀, h2⟩ := (F.stretch G).exists_nhdsSet_le_charge hA' hS
    (fun x hx => hΛ hx (by norm_num)) hx hε₁ fun V hV => by
      refine (Ultrafilter.eventually_not.2 fun h => hxA ?_).mono fun n hn => not_le.1 hn
      exact (isCalmAt_stretch_iff hA P.isCompact_core fun _ => P.metric_eq_one l₀).1
        (h1 hA' ⟨V, hV, h⟩ (hΛ hx hε₁))
  refine ⟨ε₁ / 8, by positivity, V₀, hV₀, fun V hV hVV hVm => ?_⟩
  filter_upwards [h2 V hV hVV hVm] with n hn
  rwa [← setIntegral_chargeDensity_stretch G (hA n) hVm]

/-- **Energy of solutions which concentrates at finitely many points** off the perturbation can be
removed. -/
theorem Family.IsAdapted.canBeFilled (hP : P.IsAdapted W) (hPC : P.IsWithin C) (hC : IsClosed C)
    (ht : Tendsto t l atTop) (ha : Tendsto a l (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (hS : S.Finite) (hSC : Disjoint S C) (hI : ∀ x ∈ S, ¬IsClopenOnStrata I {x})
    (h0 : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, (P.problem Z).equation (a n, A n) y = 0)
    (hann : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ V', ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ)
    (hF : ∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, F.IsCalmAt l A y) :
    (F.stretch (P.metric l₀)).CanBeFilled l (fun n => (P.metric l₀).components (A n)) S := by
  set G := P.metric l₀
  have hG1 (x : M) (hx : x ∉ P.core) : G.toFun x = 1 := P.metric_eq_one l₀ hx
  obtain ⟨R, hR, hG, Q, -, -, hQ, -⟩ := hP.exists_perturbation l₀ isCompact_empty
  refine QuaternionBundle.canBeFilled ht (fun n => (F.isConnection_components G).2 (hA n)) hS hI
    (fun x hx δ hδ => exists_lintegral_sdiff_stretch_le hA P.isCompact_core hG1 (hann x hx) hδ)
    (fun x hx δ hδ => ?_) fun x hx => ?_
  · obtain ⟨b, V, hV, hn⟩ := Family.exists_norm_selfDualCurvature_le hQ ha hA (b := 0)
      ((h0 x hx).imp fun V hV => ⟨hV.1, hV.2.mono fun n hn y hy =>
        (norm_eq_zero.2 (hn y hy)).le⟩) hδ
    exact ⟨b, V, hV, fun V' _ => hn.mono fun n hn y hy => hn y hy.1⟩
  · obtain ⟨V, hV, hn⟩ := h0 x hx
    filter_upwards [hF x hx, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (inter_mem hV
      (hC.isOpen_compl.mem_nhds (disjoint_left.1 hSC hx))))] with y hy hyV
    have hyV := mem_interior_iff_mem_nhds.1 hyV
    obtain ⟨V', hV', h1⟩ := Family.exists_tendsto_eLpNorm_equation hQ ha hA (b := 1)
      ⟨V, mem_of_superset hyV inter_subset_left, MetricFrame.isSmallOn_of_forall
        (fun b hb => hn.mono fun n hn y hy => (norm_eq_zero.2 (hn y hy)).trans_le hb.le) one_pos⟩
      ((isCalmAt_stretch_iff hA P.isCompact_core hG1).2 hy)
    refine ⟨interior V' ∩ Cᶜ, inter_mem (interior_mem_nhds.2 hV')
      (mem_of_superset hyV inter_subset_right), fun p hp =>
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 p hp) (fun _ => zero_le)
          fun n => (eLpNorm_congr_ae ((ae_restrict_mem (isOpen_interior.inter
            hC.isOpen_compl).measurableSet).mono fun x hx => ?_)).trans_le (eLpNorm_mono_measure _
              (Measure.restrict_mono (inter_subset_left.trans interior_subset) le_rfl))⟩
    have h2 : (P.rebase l₀).term l₀ (G.components (A n)) x = 0 := hPC.term_eq_zero hx.2 l₀ _
    rw [← hQ] at h2
    exact (add_zero _).symm.trans (congrArg _ h2.symm)

end Sequence

end FurtherProofs.Orbifold
