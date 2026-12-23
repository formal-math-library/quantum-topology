/-
Trajectories of finite energy tend to zeros of the gradient exponentially.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Drift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.System
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The ends of trajectories of finite energy

If the functional is Morse at all zeros of its gradient, a trajectory on a half line whose energy is
finite tends to such a zero, exponentially in all Sobolev norms.  A flow line that moves has a
definite energy near some time.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToField_atTop`: half lines to the right.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToField_atBot`: half lines to the left.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_lt_localEnergy`: the energy of a flow line.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The mass of a function in a window which moves to infinity. -/
private theorem tendsto_integral_window {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {a E : ℝ} (h : ∀ b ≥ a, ∫ t in a..b, f t ≤ E) (r s : ℝ) :
    Tendsto (fun t => ∫ x in (t - r)..(t + s), f x) atTop (𝓝 0) := by
  have hi := fun a b => hf.intervalIntegrable (μ := volume) a b
  have hm : Monotone fun b => ∫ t in a..b, f t := fun b c hbc => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hbc fun t _ => hf0 t
    simp only
    exact (le_add_of_nonneg_right h2).trans_eq h1
  have hb : BddAbove (range fun b => ∫ t in a..b, f t) := ⟨E, by
    rintro _ ⟨b, rfl⟩
    exact (hm (le_max_left b a)).trans (h _ (le_max_right b a))⟩
  have h1 := tendsto_atTop_ciSup hm hb
  have h2 := (h1.comp (tendsto_atTop_add_const_right _ s tendsto_id)).sub
    (h1.comp (tendsto_atTop_add_const_right _ (-r) tendsto_id))
  rw [sub_self] at h2
  refine h2.congr fun t => ?_
  exact intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **The velocity along a quiet segment** decays from both ends, at a rate that is the same for all
trajectories and all orders. -/
theorem IsMorse.exists_velocity_le : ∃ δ > 0, ∀ k : ℕ, ∃ η > 0,
    ∀ (z : ℝ → MonopoleFloer.Field Y) (m : ℝ),
    IsFlowIn he u q Ω (Icc (m - 2) (m + 3)) z → localEnergy e z m ≤ η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, m ∈ Icc a b → IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z →
    (∀ t ∈ Icc a b, localEnergy e z t ≤ η) → ∀ t ∈ Icc a b,
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤
        C * (√(localEnergy e z a) * Real.exp (-δ * (t - a)) +
          √(localEnergy e z b) * Real.exp (-δ * (b - t))) := by
  obtain ⟨S, hS⟩ := hM.exists_isStationarySystem hu hu0 hq
  obtain ⟨δ, hδ, h9⟩ := hM.exists_pathNormNat_velocity_le hu hu0 hq
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨A, hA⟩ := (hS.finite.image (fieldNorm e (k + 2))).bddAbove
  obtain ⟨η, hη, B, hB⟩ := h9 (k + 2) (A + 1)
  obtain ⟨η', hη', h7⟩ := hS.exists_near hu hu0 hq hM.toIsRegion (k + 2) one_pos
  refine ⟨min η η', lt_min hη hη', fun z m hz hm => ?_⟩
  obtain ⟨x, hx, g, hg, hgx⟩ := h7 z m hz (hm.trans (min_le_right _ _))
  have hgi := inv_mem_gaugeGroup hg
  obtain ⟨D, hD⟩ := exists_pathNormNat_turnField_le (he := he) hu hu0 k
    (max (fieldNorm e k (z m)) (fieldNorm e k (gaugeField he u (fun y => (g y)⁻¹) (z m))))
  have hD := hD _ hgi (z m) (isSmoothField_slice hz.1.1 m) (le_max_left _ _) (le_max_right _ _)
  refine ⟨|D| * |B|, by positivity, fun a b hab hzab hle t ht => ?_⟩
  have hw := hzab.gaugeField hM.toIsRegion hu hu0 hq hg
  have hxs := (hS.isStationary x hx).smooth
  have hwm := isSmoothField_slice hw.1.1 m
  have h0 : fieldNorm e (k + 2) (gaugeField he u g (z m)) ≤ A + 1 := by
    have h1 := fieldNorm_add_le he (k + 2) (x := gaugeField he u g (z m) - x)
      ⟨hwm.1.sub hxs.1, hwm.2.sub hxs.2⟩ hxs
    rw [sub_add_cancel] at h1
    linarith [hA ⟨x, hx, rfl⟩, hgx m
        ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_two⟩]
  have h1 := hB _ a b hw (fun t ht => by
    rw [localEnergy_gaugeField hz.1.1 hu0 hg]
    exact (hle t ht).trans (min_le_left _ _)) ⟨m, hab, h0⟩ t ht
  rw [localEnergy_gaugeField hz.1.1 hu0 hg, localEnergy_gaugeField hz.1.1 hu0 hg] at h1
  set E := √(localEnergy e z a) * Real.exp (-δ * (t - a)) +
    √(localEnergy e z b) * Real.exp (-δ * (b - t)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hv : IsSmoothFamily fun s => timeDeriv 1 (fun t => gaugeField he u g (z t)) (t + s) :=
    isSmoothFamily_comp (MonopoleFloer.isSmoothFamily_timeDeriv hw.1.1 1)
      (contDiff_const.add contDiff_id)
  have h2 := hD _ hv
  have h3 : (fun s => turnField he u (fun y => (g y)⁻¹)
      (timeDeriv 1 (fun t => gaugeField he u g (z t)) (t + s))) =
      fun s => timeDeriv 1 z (t + s) := funext fun s => by
    rw [timeDeriv_gaugeField he g hz.1.1]
    simpa only [inv_inv] using turnField_inv (he := he) hu0 hgi (timeDeriv 1 z (t + s))
  rw [h3] at h2
  have h4 := (pathNormNat_succ_le he hv k).1.trans (pathNormNat_succ_le he hv (k + 1)).1
  calc _ ≤ |D| * pathNormNat e k _ :=
        h2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg _))
    _ ≤ |D| * (|B| * E) := mul_le_mul_of_nonneg_left (h4.trans (h1.trans
        (mul_le_mul_of_nonneg_right (le_abs_self B) hE0))) (abs_nonneg D)
    _ = |D| * |B| * E := (mul_assoc _ _ _).symm

omit hM in
/-- A smooth pair to which a trajectory tends while it slows down is a zero of the gradient. -/
theorem isStationary_of_tendsToField {l : Filter ℝ} [l.NeBot]
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hlim : TendsToField e l z x) {f : ℝ → ℝ} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ t in l, timeDeriv 1 z t = -gradient he u q (z t) ∧
      pathNormNat e 1 (fun s => timeDeriv 1 z (t + s)) ≤ f t) : IsStationary he u q x := by
  obtain ⟨ε, hε, C, hC, h1⟩ := exists_fieldNorm_gradient_near (he := he) hu hu0 hq le_rfl hx
  obtain ⟨A, hA, h2⟩ := exists_fieldNorm_le_pathNormNat he 0
  have hz' := isSmoothField_slice hz
  have hk := (tendsToField_iff he hz' hx).1 hlim
  have hg : ∀ {y}, IsSmoothField y → IsSmoothField (gradient he u q y) := fun hy =>
    isSmoothField_apply (isSmoothMap_gradient (SeibergWitten.contMDiff_direction he u hu hu0)
      hq.smooth) hy
  have h3 : Tendsto (fun t => C * fieldNorm e 3 (z t - x) + A * f t) l (𝓝 0) := by
    simpa using ((hk 3).const_mul C).add (hf.const_mul A)
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  refine ⟨hx, eq_of_fieldNorm_sub_le_zero he (k := 0) (hg hx) h0 (ge_of_tendsto h3 ?_)⟩
  filter_upwards [h, (hk 2).eventually_le_const hε] with t ht hxt
  have h4 := h2 _ (isSmoothFamily_comp (MonopoleFloer.isSmoothFamily_timeDeriv hz 1)
    (contDiff_const.add contDiff_id) : IsSmoothFamily fun s => timeDeriv 1 z (t + s)) 0 (by simp)
  have h5 := fieldNorm_sub_le he (hg hx) (hg (hz' t)) h0 0
  have h6 := (fieldNorm_zero_le 2 _).trans (h1 (z t) (hz' t) hxt)
  rw [fieldNorm_sub_comm he (hg hx) (hg (hz' t))] at h5
  rw [add_zero, ht.1, ← zero_sub, fieldNorm_sub_comm he h0 (hg (hz' t))] at h4
  linarith [mul_le_mul_of_nonneg_left ht.2 hA]

/-- **Half lines to the right**: a trajectory of finite energy tends to a zero of the
gradient. -/
theorem IsMorse.exists_tendsToField_atTop : ∃ δ > 0, ∀ (z : ℝ → MonopoleFloer.Field Y) (a E : ℝ),
    (∀ b ≥ a, IsFlowIn he u q Ω (Icc a b) z ∧
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    ∃ x, IsStationary he u q x ∧ TendsToField e atTop z x ∧ ∀ k, ∃ C : ℝ, ∀ t ≥ a,
      pathNormNat e k (fun s => z (t + s) - x) ≤ C * Real.exp (-δ * t) := by
  obtain ⟨δ, hδ, hv⟩ := hM.exists_velocity_le hu hu0 hq
  refine ⟨δ, hδ, fun z a E h => ?_⟩
  have hz := (h a le_rfl).1.1.1
  have hflow : ∀ s t, a ≤ s → IsFlowIn he u q Ω (Icc s t) z := fun s t hs =>
    (h (max a t) (le_max_left _ _)).1.mono (Icc_subset_Icc hs (le_max_right _ _))
  have hE : Tendsto (localEnergy e z) atTop (𝓝 0) := tendsto_integral_window
    (continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0)
    (fun t => sq_nonneg _) (fun b hb => (h b hb).2) 2 3
  have hdecay : ∀ k, ∃ C T : ℝ, ∀ t ≥ T,
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (-δ * t) := fun k => by
    obtain ⟨η, hη, hv⟩ := hv k
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((hE.eventually_le_const hη).and
      (eventually_ge_atTop (a + 2)))
    obtain ⟨C, hC, hv⟩ := hv z m (hflow _ _ (le_sub_iff_add_le.2 (hm m le_rfl).2)) (hm m le_rfl).1
    refine ⟨C * √(localEnergy e z m) * Real.exp (δ * m), m, fun t ht => ?_⟩
    have h1 : Tendsto (fun b => C * (√(localEnergy e z m) * Real.exp (-δ * (t - m)) +
        √(localEnergy e z b) * Real.exp (-δ * (b - t)))) atTop
        (𝓝 (C * (√(localEnergy e z m) * Real.exp (-δ * (t - m)) + √0 * 0))) := by
      refine (((Real.continuous_sqrt.tendsto 0).comp hE).mul ?_).const_add _ |>.const_mul _
      refine Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ _
        tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
    refine (ge_of_tendsto h1 ((eventually_ge_atTop t).mono fun b hb => hv m b
      ⟨le_rfl, ht.le.trans hb⟩ (hflow _ _ (le_sub_iff_add_le.2 (hm m le_rfl).2))
      (fun r hr => (hm r hr.1).1) t ⟨ht, hb⟩)).trans_eq ?_
    rw [Real.sqrt_zero, zero_mul, add_zero, mul_assoc C, mul_assoc C, mul_assoc √_, ← Real.exp_add]
    ring_nf
  obtain ⟨x, hx, hlim, hk⟩ := exists_pathNormNat_sub_le_exp he hz hδ hdecay
  obtain ⟨C, T, hC⟩ := hdecay 1
  refine ⟨x, isStationary_of_tendsToField hu hu0 hq hz hx hlim (f := fun t =>
    C * Real.exp (-δ * t)) ?_ ?_, hlim, fun k => hk k a⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  · filter_upwards [eventually_ge_atTop a, eventually_ge_atTop T] with t ha hT
    exact ⟨(hflow t t ha).1.2 t ⟨le_rfl, le_rfl⟩, hC t hT⟩

/-- **Half lines to the left**: a trajectory of finite energy tends to a zero of the
gradient. -/
theorem IsMorse.exists_tendsToField_atBot : ∃ δ > 0, ∀ (z : ℝ → MonopoleFloer.Field Y) (b E : ℝ),
    (∀ a ≤ b, IsFlowIn he u q Ω (Icc a b) z ∧
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    ∃ x, IsStationary he u q x ∧ TendsToField e atBot z x ∧ ∀ k, ∃ C : ℝ, ∀ t ≤ b - 1,
      pathNormNat e k (fun s => z (t + s) - x) ≤ C * Real.exp (δ * t) := by
  obtain ⟨δ, hδ, hv⟩ := hM.exists_velocity_le hu hu0 hq
  refine ⟨δ, hδ, fun z b E h => ?_⟩
  have hz := (h b le_rfl).1.1.1
  have hflow : ∀ s t, t ≤ b → IsFlowIn he u q Ω (Icc s t) z := fun s t ht =>
    (h (min b s) (min_le_left _ _)).1.mono (Icc_subset_Icc (min_le_right _ _) ht)
  have hE : Tendsto (localEnergy e z) atBot (𝓝 0) := by
    have hf := continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0
    refine ((tendsto_integral_window (hf.comp continuous_neg) (fun t => sq_nonneg _) (a := -b)
      (E := E) (fun a ha => ?_) 3 2).comp tendsto_neg_atBot_atTop).congr fun t => ?_
    · have h1 := intervalIntegral.integral_comp_neg (a := -b) (b := a)
        fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2
      rw [neg_neg] at h1
      exact h1.trans_le (h (-a) (neg_le.2 ha)).2
    · have h1 := intervalIntegral.integral_comp_neg (a := -t - 3) (b := -t + 2)
        fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2
      refine h1.trans ?_
      simp only [localEnergy]
      ring_nf
  have hdecay : ∀ k, ∃ C T : ℝ, ∀ t ≤ T,
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (δ * t) := fun k => by
    obtain ⟨η, hη, hv⟩ := hv k
    obtain ⟨m, hm⟩ := eventually_atBot.1 ((hE.eventually_le_const hη).and
      (eventually_le_atBot (b - 3)))
    obtain ⟨C, hC, hv⟩ := hv z m (hflow _ _ (le_sub_iff_add_le.1 (hm m le_rfl).2)) (hm m le_rfl).1
    refine ⟨C * √(localEnergy e z m) * Real.exp (-δ * m), m, fun t ht => ?_⟩
    have h1 : Tendsto (fun a => C * (√(localEnergy e z a) * Real.exp (-δ * (t - a)) +
        √(localEnergy e z m) * Real.exp (-δ * (m - t)))) atBot
        (𝓝 (C * (√0 * 0 + √(localEnergy e z m) * Real.exp (-δ * (m - t))))) := by
      refine (((Real.continuous_sqrt.tendsto 0).comp hE).mul ?_).add_const _ |>.const_mul _
      refine Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_left _ t
        tendsto_neg_atBot_atTop).const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
    refine (ge_of_tendsto h1 ((eventually_le_atBot t).mono fun a ha => hv a m
      ⟨ha.trans ht, le_rfl⟩ (hflow _ _ (le_sub_iff_add_le.1 (hm m le_rfl).2))
      (fun r hr => (hm r hr.2).1) t ⟨ha, ht⟩)).trans_eq ?_
    rw [Real.sqrt_zero, zero_mul, zero_add, mul_assoc C, mul_assoc C, mul_assoc √_, ← Real.exp_add]
    ring_nf
  obtain ⟨x, hx, hlim, hk⟩ := exists_pathNormNat_sub_le_exp' he hz hδ hdecay
  obtain ⟨C, T, hC⟩ := hdecay 1
  refine ⟨x, isStationary_of_tendsToField hu hu0 hq hz hx hlim (f := fun t =>
    C * Real.exp (δ * t)) ?_ ?_, hlim, fun k => hk k (b - 1)⟩
  · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul C
  · filter_upwards [eventually_le_atBot b, eventually_le_atBot T] with t hb hT
    exact ⟨(hflow t t hb).1.2 t ⟨le_rfl, le_rfl⟩, hC t hT⟩

/-- **A flow line that moves** has a definite energy near some time. -/
theorem IsMorse.exists_lt_localEnergy : ∃ η > 0, ∀ (x y : MonopoleFloer.Field Y)
    (z : ℝ → MonopoleFloer.Field Y), IsFlowLine he u q x y z → (∀ t, z t ∈ Ω) →
      (∃ t, z t ≠ z 0) → ∃ t, η < localEnergy e z t := by
  obtain ⟨η, hη, δ, hδ, C, h8⟩ := hM.exists_localEnergy_le hu hu0 hq
  refine ⟨η, hη, fun x y z hz hΩ hne => ?_⟩
  by_contra! hle
  have hf := continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1) 0
  have h0 : ∀ t, 0 ≤ localEnergy e z t := fun t =>
    intervalIntegral.integral_nonneg
        (le_add_of_le_of_nonneg (sub_le_self _ zero_le_two) (by norm_num)) fun s _ => sq_nonneg _
  have h1 : ∀ t, localEnergy e z t = 0 := fun t => by
    refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun r : ℝ =>
      |C| * (η * Real.exp (-δ * r) + η * Real.exp (-δ * r))) ?_ ?_) (h0 t)
    · have h2 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
      simpa using ((h2.const_mul η).add (h2.const_mul η)).const_mul |C|
    · filter_upwards [eventually_ge_atTop 0] with r hr
      have h2 := h8 z (t - r) (t + r) ⟨⟨hz.smooth, fun t _ => hz.flow t⟩, fun t _ => hΩ t⟩
        (fun t _ => hle t) t ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
      rw [sub_sub_cancel, add_sub_cancel_left] at h2
      refine h2.trans ?_
      gcongr
      · exact add_nonneg (mul_nonneg (h0 _) (Real.exp_pos _).le)
          (mul_nonneg (h0 _) (Real.exp_pos _).le)
      · exact le_abs_self C
      · exact hle _
      · exact hle _
  have h2 : ∀ t, fieldNorm e 0 (timeDeriv 1 z t) = 0 := fun t => by
    by_contra hne
    refine (intervalIntegral.integral_pos (a := t - 2) (b := t + 3)
        (lt_add_of_lt_of_nonneg (sub_lt_self _ zero_lt_two) (by norm_num)) hf.continuousOn
      (fun s _ => sq_nonneg _) ⟨t,
          ⟨sub_le_self _ zero_le_two, le_add_of_nonneg_right (by norm_num)⟩, ?_⟩).ne'
          (h1 t)
    exact sq_pos_of_ne_zero hne
  have h3 : ∀ s t, s ≤ t → z t = z s := fun s t hst => by
    have h3 := fieldNorm_sub_le_integral_timeDeriv he 0 hz.smooth hst
    simp only [h2, intervalIntegral.integral_zero] at h3
    exact eq_of_fieldNorm_sub_le_zero he (isSmoothField_slice hz.smooth t)
      (isSmoothField_slice hz.smooth s) h3
  obtain ⟨t, ht⟩ := hne
  exact ht ((le_total 0 t).elim (h3 0 t) fun h => (h3 t 0 h).symm)

end FurtherProofs.MonopoleKnot
