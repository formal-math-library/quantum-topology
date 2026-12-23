/-
The charge bounds the energy of solutions on each part of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.TimeEnergy

/-!
# Energy and charge on parts of a four-manifold

Let a connection solve the equation of a family on a part of a four-manifold.  On a compact set the
charge bounds its energy, for all parameters near a given one, and so it does on an end from some
time on.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_setIntegral_energyDensity_le`: compact sets.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_lintegral_end_eq`: ends.
* `FurtherProofs.InstantonKnot.Family.IsAdapted.exists_forall_selfDualCurvature_add`: the equation
  on a part of an end.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The charge and the self-dual part of the curvature for a metric near a given one bound the
energy. -/
private theorem MetricFrame.IsSmoothFamily.exists_energyDensity_le_charge {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (F : QuaternionBundle T) {K : Set M} (hK : IsCompact K)
    (l₀ : Λ) {b : ℝ} (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∀ A : M → FormSpace,
      F.forms.IsSmoothAt A x →
        ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2 ≤ b →
          F.energyDensity A x ≤ C * (F.chargeDensity A x + C) := by
  obtain ⟨C, hC, h1⟩ := F.exists_energyDensity_le_stretch (G l₀) hK
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (G l₀).continuous_det.continuousOn
  obtain ⟨D', hD'⟩ := hK.exists_bound_of_continuousOn
    ((G l₀).continuous_det.inv₀ fun x => ((G l₀).det_pos x).ne').continuousOn
  set d := |D| + 1
  set d' := |D'| + 1
  have hd : 0 < d := by positivity
  have hd' : 0 < d' := by positivity
  have h2 : ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ((G l).toFun x).det < d ∧ d'⁻¹ < ((G l).toFun x).det := by
    refine hK.eventually_forall_of_forall_eventually fun x hx =>
      (hG.continuous_det.continuousAt.eventually_lt continuousAt_const
        (((le_abs_self _).trans ((hD x hx).trans (le_abs_self D))).trans_lt (lt_add_one _))).and
          (continuousAt_const.eventually_lt hG.continuous_det.continuousAt ?_)
    rw [inv_lt_comm₀ hd' ((G l₀).det_pos x)]
    exact ((le_abs_self _).trans ((hD' x hx).trans (le_abs_self D'))).trans_lt (lt_add_one _)
  refine ⟨8 * C * d + b * d' + 1, by positivity, ?_⟩
  filter_upwards [h2, hG.eventually_energyDensity_le F hK l₀] with l h2 h3 x hx A hA hAb
  obtain ⟨h4, h5⟩ := h2 x hx
  have h6 := (h1 x hx A hA).trans (mul_le_mul_of_nonneg_left (h3 x hx A hA).2 hC.le)
  have h7 := (F.stretch (G l)).energyDensity_nonneg ((G l).components A) x
  rw [(F.stretch (G l)).energyDensity_eq, F.chargeDensity_stretch (G l) hA] at h6 h7
  set t := ((G l).toFun x).det
  set q := F.chargeDensity A x
  have ht : 0 < t := (G l).det_pos x
  have h8 : b ≤ 2 * t * (b * d') := by
    have h8 : 1 ≤ t * d' := by
      rw [← inv_mul_cancel₀ hd'.ne']
      exact mul_le_mul_of_nonneg_right h5.le hd'.le
    nlinarith
  have h9 : 0 ≤ q + b * d' := by
    have h9 : 0 ≤ 2 * t * (q + b * d') := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h9
  calc F.energyDensity A x ≤ C * (4 * (b + 2 * (t * q))) := h6.trans (by gcongr)
    _ ≤ C * (4 * (2 * t * (q + b * d'))) := by gcongr; linarith
    _ = 8 * C * t * (q + b * d') := by ring
    _ ≤ (8 * C * d + b * d' + 1) * (q + (8 * C * d + b * d' + 1)) := by
        refine mul_le_mul ?_ ?_ h9 (by positivity)
        · have h10 : 8 * C * t ≤ 8 * C * d := by gcongr
          linarith [mul_nonneg hb hd'.le]
        · linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hC) hd]

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {F : QuaternionBundle T}

/-- **The charge bounds the energy on a compact set** for solutions of the equations of a family
there. -/
theorem Family.exists_setIntegral_energyDensity_le {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (P : Family F Λ) (l₀ : Λ) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∃ c, ∀ᶠ l in 𝓝 l₀, ∀ A : M → FormSpace, F.IsConnection A →
      (∀ x ∈ K, F.theory.equation (P.metric l) A x + P.term l A x = 0) →
        ∫ x in K, F.energyDensity A x ∂T.volume ≤
          C * (∫ x in K, F.chargeDensity A x ∂T.volume + c) := by
  obtain ⟨b, hb⟩ := P.exists_norm_term_le l₀
  obtain ⟨C, hC, h⟩ := P.isSmoothFamily_metric.exists_energyDensity_le_charge F hK l₀
    (sq_nonneg (b : ℝ))
  refine ⟨C, hC, C * T.volume.real K, ?_⟩
  filter_upwards [h, hb] with l h1 h2 A hA h0
  have hE := (continuous_energyDensity hA).continuousOn.integrableOn_compact (μ := T.volume) hK
  have hq := (continuous_chargeDensity hA).continuousOn.integrableOn_compact (μ := T.volume) hK
  have h3 : ∫ x in K, F.energyDensity A x ∂T.volume ≤
      ∫ x in K, C * (F.chargeDensity A x + C) ∂T.volume := by
    refine setIntegral_mono_on hE ((hq.add (integrableOn_const hK.measure_lt_top.ne)).const_mul C)
      hK.measurableSet fun x hx => h1 x hx A (hA.1.isSmoothAt x) ?_
    have h4 := eq_neg_of_add_eq_zero_left (h0 x hx)
    have h5 : ∑ i, ‖(F.stretch (P.metric l)).selfDualCurvature
        ((P.metric l).components A) i x‖ ^ 2 = ‖F.theory.equation (P.metric l) A x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    rw [h5, h4, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (h2 A hA x) 2
  refine h3.trans_eq ?_
  rw [integral_const_mul, integral_add hq (integrableOn_const hK.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul]
  ring

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

omit [I.Boundaryless] [T2Space M] in
/-- **Solutions on a part of an end** solve the equation of the end there, from a time on which is
the same for all of them. -/
theorem Family.IsAdapted.exists_forall_selfDualCurvature_add {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsAdapted W) :
    ∃ R, 0 ≤ R ∧ ∀ (l : Λ) (A : M → FormSpace), F.IsConnection A → ∀ k t y, R < ε k * t →
      F.theory.equation (P.metric l) A ((W.endAt k).map (t, y)) +
        P.term l A ((W.endAt k).map (t, y)) = 0 → ∀ i : Fin 3,
      F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
        (N k).term.toFun ((W.toEnd k).slice A t) y i = 0 := by
  obtain ⟨R, hR, hc, h⟩ := hP.exists_isSliceTermAfter
  refine ⟨R, hR, fun l A hA k t y ht h0 i => ?_⟩
  have h1 : P.term l A ((W.endAt k).map (t, y)) = _ := h l k A hA t y ht
  have h2 : W.time ((W.endAt k).map (t, y)) = ε k * t := W.isEndSystem.apply_map k (t, y)
    (((W.endAt k).mem_source_map _).2 (hR.trans_lt ht))
  rw [F.equation_congr (G' := 1) (hA.1.isSmoothAt _)
    (P.metric_eq_one l (hc _ (ht.trans_eq h2.symm))),
    equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt _), h1] at h0
  exact congrArg (fun v : FormSpace => v i.succ) h0

variable [J.Boundaryless] {k : κ} {A : M → FormSpace} {a : ℝ}

omit [T2Space M] in
/-- **The charge bounds the energy on an end** of solutions there. -/
theorem QuaternionBundle.Ends.exists_lintegral_end_eq (hA : F.IsConnection A) (ha : 0 ≤ a)
    (h : (W.toEnd k).IsSolutionAfter A a)
    (hi : IntegrableOn (fun p => F.chargeDensity A ((W.endAt k).map p)) {p | a < ε k * p.1}
      (N k).frame.cylinder.volume) : ∃ e : ℝ≥0,
    ∫⁻ x in {x | a < W.time x} ∩ (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume = e ∧
      e ≤ ∫ p in {p | a < ε k * p.1}, F.chargeDensity A ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume + 2 * (N k).term.bound := by
  have hS : IsOpen {p : ℝ × (N k).Slice | a < ε k * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  set j := (W.endAt k).map.restrOpen _ hS with hj
  have hs : j.source = {p | a < ε k * p.1} :=
    inter_eq_right.2 fun p (hp : a < ε k * p.1) =>
      ((W.endAt k).mem_source_map p).2 (ha.trans_lt hp)
  have ht : j.target = {x | a < W.time x} ∩ (W.endAt k).map.target := by
    rw [← j.image_source_eq_target, hs]
    refine Subset.antisymm (image_subset_iff.2 fun p (hp : a < ε k * p.1) => ?_) ?_
    · have hp' := ((W.endAt k).mem_source_map p).2 (ha.trans_lt hp)
      exact ⟨hp.trans_eq (W.isEndSystem.apply_map k p hp').symm, (W.endAt k).map.map_source hp'⟩
    · rintro _ ⟨hx, hxt⟩
      obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.ge hxt
      exact ⟨p, lt_of_lt_of_eq hx (W.isEndSystem.apply_map k p hp), rfl⟩
  have hid := (W.endAt k).isIdentification.restrOpen hS
  have hsol : F.IsSolution (fun _ x => WithLp.toLp 2 (Fin.cons 0 fun i =>
      -F.selfDualCurvature A i x)) A :=
    ⟨hA, fun i x => add_neg_cancel _⟩
  have hO : {t | a < ε k * t}.OrdConnected :=
    (convex_halfSpace_gt (LinearMap.mulLeft ℝ (ε k)).isLinear a).ordConnected
  have hc := continuous_chargeDensity hA
  have hi' : IntegrableOn (F.chargeDensity A) j.target T.volume := by
    rw [IntegrableOn, ← hid.map_restrict]
    refine (integrable_map_measure hc.aestronglyMeasurable hid.aemeasurable).2 ?_
    rw [← hj, hs]
    exact hi
  obtain ⟨h1, h2⟩ := hsol.setIntegral_sum_sq_le hi' hid (O := {t | a < ε k * t})
    (hs.trans (by ext p; simp)) hO (N k).term fun p hp i =>
      neg_eq_of_add_eq_zero_right (h p.1 p.2 (hs.le hp) i)
  have h3 : ∫ x in j.target, F.chargeDensity A x ∂T.volume =
      ∫ p in {p | a < ε k * p.1}, F.chargeDensity A ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume := by
    rw [← hs]
    exact (hid.integral_comp hc.aestronglyMeasurable).symm
  have h4 : 0 ≤ ∫ x in j.target, ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨Real.toNNReal _, ?_, (Real.coe_toNNReal _ h4).trans_le (h2.trans_eq (by rw [h3]))⟩
  rw [← ht]
  refine (setLIntegral_congr_fun j.open_target.measurableSet fun x hx => ?_).trans
    (ofReal_integral_eq_lintegral_ofReal h1
      (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
  rw [endDensity, if_pos (ha.trans_lt (ht.le hx).1)]

end FurtherProofs.InstantonKnot
