/-
Solutions on longer and longer pieces of a cylinder converge to trajectories.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Solution

/-!
# Limits of solutions on a cylinder

Solutions with bounded energy on longer and longer pieces of the cylinder over a closed
three-orbifold converge in smaller windows to a trajectory, up to bubbles.  The windows can be
chosen so that the solutions have less and less energy near their ends.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isTrajectoryLimit`: the trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

omit [J.Boundaryless] in
/-- The time on the cylinder. -/
theorem time_le_iff {T : ℝ} (hT : 0 ≤ T) (p : ℝ × N.Slice) :
    N.cylinder.time p ≤ T ↔ |p.1| ≤ T + 1 := by
  have h1 (hp : 1 < |p.1|) : N.cylinder.time p = |p.1| - 1 := by
    rcases lt_abs.1 hp with hp' | hp'
    · have h1 := N.cylinder.time_map (.inr 0) (p := (p.1 - 1, p.2)) (by
        show 0 < 1 * (p.1 - 1)
        linarith)
      rw [abs_of_pos (by linarith)]
      refine Eq.trans (congrArg N.cylinder.time ?_) (h1.trans (one_mul _))
      exact Prod.ext (sub_add_cancel p.1 1).symm rfl
    · have h1 := N.cylinder.time_map (.inl 0) (p := (p.1 + 1, p.2)) (by
        show 0 < -1 * (p.1 + 1)
        linarith)
      rw [abs_of_neg (by linarith)]
      refine Eq.trans (congrArg N.cylinder.time ?_) (h1.trans ?_)
      · exact Prod.ext (add_neg_cancel_right p.1 1).symm rfl
      · show -1 * (p.1 + 1) = -p.1 - 1
        ring
  rcases lt_or_ge 1 |p.1| with hp | hp
  · rw [h1 hp, sub_le_iff_le_add]
  · refine iff_of_true (le_trans (not_lt.1 fun h => ?_) hT) (by linarith)
    have h2 : p ∈ ⋃ k, (N.cylinder.endAt k).map.target :=
      N.cylinder.isEndSystem.iUnion_target.symm ▸ h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    rcases k with k | k
    · have h3 := (N.frame.mem_target_cylinderEnd (ε := -1) (by norm_num) p).1 hk
      linarith [neg_abs_le p.1]
    · have h3 := (N.frame.mem_target_cylinderEnd (ε := 1) (by norm_num) p).1 hk
      linarith [le_abs_self p.1]

omit [J.Boundaryless] in
/-- All strata of the cylinder have ends. -/
theorem exists_time_pos (U : Set (ℝ × N.Slice)) (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod J) U)
    (hne : U.Nonempty) : ∃ p ∈ U, 0 < N.cylinder.time p := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨(2, p.2), (hU.mem_iff p.2 _ _).1 hp, not_le.1 fun h => ?_⟩
  have h1 := (N.time_le_iff le_rfl _).1 h
  norm_num at h1

variable {N} {ι : Type*}

omit [J.Boundaryless] in
/-- The points of the cylinder up to a time. -/
private theorem setOf_time_le {T : ℝ} (hT : 0 ≤ T) :
    {p | N.cylinder.time p ≤ T} = Icc (-(T + 1)) (T + 1) ×ˢ univ :=
  Set.ext fun p => ((N.time_le_iff hT p).trans abs_le).trans (and_iff_left (mem_univ _)).symm

/-- The charge up to a time. -/
theorem mul_setIntegral_chargeDensity_eq {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) {T : ℝ} (hT : 0 ≤ T) :
    (Real.pi ^ 2)⁻¹ * ∫ p in {p | N.cylinder.time p ≤ T}, N.bundle.cylinder.chargeDensity A p
      ∂N.frame.cylinder.volume = N.bundle.intervalCharge A (-(T + 1)) (T + 1) := by
  have h1 : IntegrableOn (N.bundle.cylinder.chargeDensity A) (Icc (-(T + 1)) (T + 1) ×ˢ univ)
      N.frame.cylinder.volume :=
    (QuaternionBundle.continuous_chargeDensity hA).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)
  rw [N.frame.volume_cylinder] at h1
  rw [QuaternionBundle.intervalCharge, setOf_time_le hT, N.frame.volume_cylinder,
    setIntegral_prod _ h1, Measure.restrict_univ, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

/-- **Limits on the cylinder** are trajectories. -/
theorem isTrajectoryLimit {l : Filter ι} {A : ι → ℝ × N.Slice → FormSpace} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hA : ∀ n, N.bundle.cylinder.IsConnection (A n))
    {C : Unit → (ℝ × N.Slice → FormSpace) → Unit} {B : ℝ × N.Slice → FormSpace}
    {s s' : N.CriticalClass} {k : ℕ}
    (h : N.cylinder.IsLimitBefore ((N.family Unit).problem C) l (fun n => ((), A n)) t ((), B)
      (limits s s') (2 * k)) : N.IsTrajectoryLimit l A (fun n => t n + 1) s s' B k where
  isSolutionOn := (equation_family_eq_zero_iff_isSolutionOn h.isField.1).1 h.equation_eq_zero
  exists_norm_le := h.isField.2
  mem_between := by
    rw [QuaternionBundle.Cobordism.between]
    convert h.mem_withLimits using 2
    funext k
    rcases k with k | k <;> rfl
  integrable := h.integrable
  exists_isNear {δ} hδ := by
    obtain ⟨R, hR⟩ := h.exists_isNear hδ
    refine ⟨R + 1, hR.mono fun n hn => ⟨fun r hr => ?_, fun r hr => ?_⟩⟩
    · have h1 : N.IsNear δ (timeSlice (A n) (r + 1 + -1)) s := hn (.inl 0) (r + 1)
        (show R ≤ -1 * (r + 1) by linarith [hr.2]) (show -1 * (r + 1) ≤ t n by linarith [hr.1])
      rwa [add_neg_cancel_right] at h1
    · have h1 : N.IsNear δ (timeSlice (A n) (r - 1 + 1)) s' := hn (.inr 0) (r - 1)
        (show R ≤ 1 * (r - 1) by linarith [hr.1]) (show 1 * (r - 1) ≤ t n by linarith [hr.2])
      rwa [sub_add_cancel] at h1
  tendsto_charge := by
    have h1 := h.tendsto_charge
    rw [show ((2 * k : ℕ) : ℝ) / 4 = k / 2 by push_cast; ring] at h1
    refine h1.congr' ?_
    filter_upwards [ht.eventually_ge_atTop 0] with n hn
    exact mul_setIntegral_chargeDensity_eq (hA n) hn
  exists_isClose {δ} hk hδ := by
    filter_upwards [h.exists_isClose (by rw [hk]) hδ, ht.eventually_ge_atTop 0]
      with n ⟨A', hA', h1, h2⟩ hn
    exact ⟨A', hA'.1, fun p hp => h1 p ((N.time_le_iff hn p).2 hp), h2⟩

/-- The energy of a solution between two times. -/
theorem lintegral_endDensity_le {A : ℝ × N.Slice → FormSpace} {r : ℝ} (hr : 0 ≤ r)
    (hA : N.term.IsSolutionOn (Ioo (-r) r) A) : ∫⁻ p in Ioo (-r) r ×ˢ univ,
      N.bundle.cylinder.endDensity N.cylinder.time A p ∂N.frame.cylinder.volume ≤
        3 * ENNReal.ofReal (∫ t in (-r)..r, N.bundle.sliceEnergy A t) +
          2 * N.term.bound ^ 2 * N.frame.cylinder.volume (Icc (-1) 1 ×ˢ univ) := by
  set f : ℝ × N.Slice → ℝ := fun p => ∑ i : Fin 3, ‖N.bundle.cylinder.curvature A 0 i.succ p‖ ^ 2
  have hf : Continuous f := hA.isConnection.continuous_sum_sq_curvature_zero
  have hf0 (p) : 0 ≤ f p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : MeasurableSet (Ioo (-r) r ×ˢ (univ : Set N.Slice)) := measurableSet_Ioo.prod .univ
  have h1 : ∫⁻ p in Ioo (-r) r ×ˢ univ, ENNReal.ofReal (f p) ∂N.frame.cylinder.volume =
      ENNReal.ofReal (∫ t in (-r)..r, N.bundle.sliceEnergy A t) := by
    have h2 : IntegrableOn f (Ioo (-r) r ×ˢ univ) N.frame.cylinder.volume :=
      (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (prod_mono_left Ioo_subset_Icc_self)
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall hf0),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    rw [N.frame.volume_cylinder] at h2 ⊢
    rw [setIntegral_prod _ h2, Measure.restrict_univ]
    rfl
  have h2 (p : ℝ × N.Slice) (hp : p ∈ Ioo (-r) r ×ˢ (univ : Set N.Slice)) :
      N.bundle.cylinder.endDensity N.cylinder.time A p ≤ 3 * ENNReal.ofReal (f p) +
        (Icc (-1) 1 ×ˢ univ).indicator (fun _ => 2 * (N.term.bound : ℝ≥0∞) ^ 2) p := by
    rcases lt_or_ge 0 (N.cylinder.time p) with h | h
    · rw [QuaternionBundle.endDensity, if_pos h]
      exact (le_mul_of_one_le_left zero_le (by norm_num)).trans le_self_add
    · have h3 : p ∈ Icc (-1 : ℝ) 1 ×ˢ (univ : Set N.Slice) := by
        have h3 := (N.time_le_iff le_rfl p).1 h
        rw [zero_add] at h3
        exact ⟨abs_le.1 h3, mem_univ _⟩
      rw [indicator_of_mem h3, QuaternionBundle.endDensity, if_neg (not_lt.2 h)]
      refine (QuaternionBundle.energyDensity_le (fun _ => 1) A p).trans (add_le_add ?_ ?_)
      · rw [QuaternionBundle.endDensity, if_pos one_pos]
      · refine mul_le_mul' le_rfl ?_
        have h4 := N.term.enorm_le p.2
          (hA.isConnection.isConnectionPath_timeSlice.isConnection p.1)
        have h5 : ∑ i, ‖N.bundle.cylinder.selfDualCurvature A i p‖ ^ 2 =
            ‖N.term.toFun (timeSlice A p.1) p.2‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add p.1 hp.1 p.2 i), norm_neg]
        rw [h5, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        exact pow_le_pow_left₀ zero_le h4 2
  refine (setLIntegral_mono' hm h2).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_Icc.prod .univ)),
    lintegral_const_mul' _ _ (by simp), h1]
  refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans_eq ?_)
  rw [lintegral_indicator_const (measurableSet_Icc.prod .univ)]

/-- The energy near a time on one end of the cylinder. -/
theorem ofReal_integral_le {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A)
    {t b : ℝ} (hb : 0 ≤ b) (ht : b + 1 ≤ t) {c : ℝ} (hc : c = -(t + 1) ∨ c = t + 1) :
    ENNReal.ofReal (∫ s in (c - b)..(c + b), N.bundle.sliceEnergy A s) ≤
      ∫⁻ p in {p | |N.cylinder.time p - t| ≤ b},
        N.bundle.cylinder.endDensity N.cylinder.time A p ∂N.frame.cylinder.volume := by
  have h1 (a c : ℝ) :
      ∫ s in (c - b)..(c + b), N.bundle.sliceEnergy (A ∘ translate N.Slice a) s =
        ∫ s in (c + a - b)..(c + a + b), N.bundle.sliceEnergy A s := by
    simp only [hA.sliceEnergy_comp_translate]
    rw [intervalIntegral.integral_comp_add_right]
    ring_nf
  rcases hc with rfl | rfl
  · have h2 := N.cylinder.ofReal_integral_sliceEnergy_le (k := .inl 0) hA
      (hA.comp_translate (-1)) (fun p _ => .rfl) hb ht
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      (h2.trans (lintegral_mono_set inter_subset_left))
    refine Eq.trans ?_ (h1 (-1) (-1 * t)).symm
    ring_nf
  · have h2 := N.cylinder.ofReal_integral_sliceEnergy_le (k := .inr 0) hA
      (hA.comp_translate 1) (fun p _ => .rfl) hb ht
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      (h2.trans (lintegral_mono_set inter_subset_left))
    refine Eq.trans ?_ (h1 1 (1 * t)).symm
    ring_nf

/-- A limit before quiet times on the cylinder is a trajectory.  Near the ends of the windows there
is less and less energy. -/
theorem exists_isTrajectoryLimit_of_isLimitBefore {l : Ultrafilter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {ρ t : ι → ℝ} (ht : Tendsto t l atTop)
    (htρ : ∀ r, ∀ᶠ n in l, t n + r ≤ ρ n) (hc : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ p in {p | R < N.cylinder.time p ∧ N.cylinder.time p < t n + r},
        N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume ≤
          ENNReal.ofReal δ) {C : Unit → (ℝ × N.Slice → FormSpace) → Unit}
    {u : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
    {B : ℝ × N.Slice → FormSpace} {m : ℕ} (hm : 2 ∣ m)
    (h : N.cylinder.IsLimitBefore ((N.family Unit).problem C) l (fun n => ((), A n)) t ((), B) u
      m) : ∃ T : ι → ℝ, Tendsto T l atTop ∧ (∀ r, ∀ᶠ n in l, T n + r ≤ ρ n) ∧ ∃ s s' B k,
      N.IsTrajectoryLimit l A T s s' B k ∧ N.IsCalmAt l A (fun n => -T n) s ∧
        N.IsCalmAt l A T s' := by
  obtain ⟨s, s', rfl⟩ : ∃ s s', u = limits s s' :=
    ⟨u (.inl 0), u (.inr 0), funext fun k => by
      rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl⟩
  obtain ⟨k, rfl⟩ := hm
  have hB := isTrajectoryLimit ht hc h
  have h1 {c : ι → ℝ} (hct : ∀ n, c n = -(t n + 1) ∨ c n = t n + 1) {r : ℝ} (hr : 0 ≤ r) :
      Tendsto (fun n => ∫ s in (c n - r)..(c n + r), N.bundle.sliceEnergy (A n) s) l (𝓝 0) := by
    have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (N.cylinder.tendsto_lintegral_of_quiet ht hq r) (.of_forall fun _ => zero_le)
      ((ht.eventually_ge_atTop (r + 1)).mono fun n hn => ofReal_integral_le (hc n) hr hn (hct n))
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun n => ?_
    exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by linarith) fun s _ =>
      QuaternionBundle.sliceEnergy_nonneg _ s)
  refine ⟨fun n => t n + 1, ?_, fun r => ?_, s, s', B, k, hB, ⟨fun {r} hr => ?_, fun {δ} hδ => ?_⟩,
    ⟨fun {r} hr => ?_, fun {δ} hδ => ?_⟩⟩
  · exact tendsto_atTop_add_const_right _ 1 ht
  · filter_upwards [htρ (r + 1)] with n hn
    linarith
  · exact h1 (fun n => .inl rfl) hr
  · obtain ⟨R, hR⟩ := hB.exists_isNear hδ
    filter_upwards [hR, ht.eventually_ge_atTop R, ht.eventually_ge_atTop 0] with n hn hR h0
    exact hn.1 _ ⟨le_rfl, by linarith⟩
  · exact h1 (fun n => .inr rfl) hr
  · obtain ⟨R, hR⟩ := hB.exists_isNear hδ
    filter_upwards [hR, ht.eventually_ge_atTop R, ht.eventually_ge_atTop 0] with n hn hR h0
    exact hn.2 _ ⟨by linarith, le_rfl⟩

/-- **Solutions with bounded energy on longer and longer pieces of the cylinder** converge to a
trajectory, up to bubbles, in windows near whose ends they have less and less energy. -/
theorem exists_isTrajectoryLimit [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    {l : Ultrafilter ι} {A : ι → ℝ × N.Slice → FormSpace} {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    (hc : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (hA : ∀ᶠ n in l, N.term.IsSolutionOn (Ioo (-ρ n) (ρ n)) (A n))
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in (-ρ n)..(ρ n), N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ T : ι → ℝ, Tendsto T l atTop ∧ (∀ r, ∀ᶠ n in l, T n + r ≤ ρ n) ∧ ∃ s s' B k,
      N.IsTrajectoryLimit l A T s s' B k ∧ N.IsCalmAt l A (fun n => -T n) s ∧
        N.IsCalmAt l A T s' := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  -- the energy is bounded
  have hsub {n : ι} {T : ℝ} (hT : 0 ≤ T) {p : ℝ × N.Slice} (hp : N.cylinder.time p ≤ T)
      (hn : T + 1 < ρ n) : p.1 ∈ Ioo (-ρ n) (ρ n) :=
    abs_lt.1 (((N.time_le_iff hT p).1 hp).trans_lt hn)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ p in {p | N.cylinder.time p < ρ n - 1},
      N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume ≤ C := by
    obtain ⟨C, hC⟩ := hE
    have h1 : N.frame.cylinder.volume (Icc (-1) 1 ×ˢ univ) < ⊤ :=
      (isCompact_Icc.prod isCompact_univ).measure_lt_top
    refine ⟨(3 * ENNReal.ofReal C + 2 * N.term.bound ^ 2 *
      N.frame.cylinder.volume (Icc (-1) 1 ×ˢ univ)).toNNReal, ?_⟩
    filter_upwards [hC, hA, hρ.eventually_gt_atTop 1] with n hC hA hn
    rw [ENNReal.coe_toNNReal (by finiteness)]
    refine (lintegral_mono_set fun p (hp : N.cylinder.time p < ρ n - 1) => ?_).trans
      ((lintegral_endDensity_le (by linarith) hA).trans (by gcongr))
    exact ⟨hsub (le_max_right _ 0) (le_max_left _ 0) (by
      linarith [max_lt hp (show 0 < ρ n - 1 by linarith)]), mem_univ _⟩
  obtain ⟨t, ht, htρ, hq⟩ := N.cylinder.exists_quiet (ρ := fun n => ρ n - 1)
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hρ) hc ⟨C, hC⟩
  -- the limit
  have h0 (r : ℝ) : ∀ᶠ n in l, ∀ p, N.cylinder.time p < t n + r →
      ((N.family Unit).problem fun _ _ => ()).equation ((), A n) p = 0 := by
    filter_upwards [hA, htρ (r + 1), htρ 1, ht.eventually_ge_atTop 0] with n hA hn hn' h0 p hp
    refine (equation_family_eq_zero_iff (hc n) () p).2 (hA.selfDualCurvature_add p.1
      (hsub (le_max_right (N.cylinder.time p) 0) (le_max_left _ _) ?_) p.2)
    linarith [max_lt (show N.cylinder.time p < ρ n - 1 by linarith)
      (show 0 < ρ n - 1 by linarith)]
  obtain ⟨u, B, m, hm, h⟩ := (N.isAdapted_family Unit).exists_isLimitBefore (l₀ := ()) (ν := 2)
    (z := fun n => ((), A n)) N.hasIndexStep.prod N.exists_time_pos hN'
    tendsto_const_nhds ht hc h0 ⟨C, by
      filter_upwards [hC, htρ 1] with n hn hn'
      exact (lintegral_mono_set fun p (hp : N.cylinder.time p ≤ t n) =>
        hp.trans_lt (by linarith)).trans hn⟩ hq
  exact exists_isTrajectoryLimit_of_isLimitBefore ht (fun r => (htρ r).mono fun n hn => by linarith)
    hc hq hm h

end FurtherProofs.Orbifold.SliceDatum
