/-
Connections whose slices on the ends have a gap at some time of each interval.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Gaps at some times

Let the slices of a connection on the ends of a manifold have a gap during one unit of time in each
interval of a given length.  Then the connection has a gap.  For along the time the length of a
section changes at most as fast as its covariant derivative allows, so it is bounded on the whole
interval by its values at the times with a gap.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_lt_of_exists`: points far out.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasGap_of_frequent`: the gap.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

open intervalIntegral in
/-- A function whose derivative is small against the function and another one is bounded in the mean
by its values on a shorter interval. -/
private theorem integral_le_of_hasDerivAt {f f' g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hbL : b + 1 ≤ a + L) (hf : ∀ r ∈ Icc a (a + L), HasDerivAt f (f' r) r)
    (hg : ContinuousOn g (Icc a (a + L))) (h0 : ∀ r, 0 ≤ f r) (h0' : ∀ r, 0 ≤ g r)
    (h : ∀ r ∈ Icc a (a + L), |f' r| ≤ (2 * L)⁻¹ * f r + 2 * L * g r) :
    ∫ r in a..a + L, f r ≤
      2 * L * (∫ r in b..b + 1, f r) + 4 * L ^ 2 * ∫ r in a..a + L, g r := by
  have hL : 0 < L := by linarith
  have hJ : a ≤ a + L := by linarith
  have hfc : ContinuousOn f (Icc a (a + L)) := fun r hr => (hf r hr).continuousAt.continuousWithinAt
  set φ : ℝ → ℝ := fun r => (2 * L)⁻¹ * f r + 2 * L * g r with hφ
  have hφc : ContinuousOn φ (Icc a (a + L)) :=
    (continuousOn_const.mul hfc).add (continuousOn_const.mul hg)
  have hφ0 (r : ℝ) : 0 ≤ φ r := by
    have := h0 r
    have := h0' r
    positivity
  have hI {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a (a + L))) :
      IntervalIntegrable u volume a (a + L) := (uIcc_of_le hJ ▸ hu).intervalIntegrable
  have hR (c d : ℝ) (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ a + L) :
      ∫ r in c..d, φ r ≤ ∫ r in a..a + L, φ r :=
    integral_mono_interval hc hcd hd (ae_of_all _ hφ0) (hI hφc)
  have key (r) (hr : r ∈ Icc a (a + L)) (s) (hs : s ∈ Icc a (a + L)) :
      f r ≤ f s + ∫ r in a..a + L, φ r := by
    rcases le_total s r with hsr | hsr
    · have hsub : Icc s r ⊆ Icc a (a + L) := Icc_subset_Icc hs.1 hr.2
      have h1 := sub_le_integral_of_hasDeriv_right_of_le hsr (hfc.mono hsub)
        (fun x hx => (hf x (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt)
        ((hφc.mono hsub).integrableOn_Icc)
        fun x hx => (le_abs_self _).trans (h x (hsub (Ioo_subset_Icc_self hx)))
      linarith [hR s r hs.1 hsr hr.2]
    · have hsub : Icc r s ⊆ Icc a (a + L) := Icc_subset_Icc hr.1 hs.2
      have h1 := sub_le_integral_of_hasDeriv_right_of_le hsr (hfc.mono hsub).neg
        (fun x hx => (hf x (hsub (Ioo_subset_Icc_self hx))).neg.hasDerivWithinAt)
        ((hφc.mono hsub).integrableOn_Icc)
        fun x hx => (neg_le_abs _).trans (h x (hsub (Ioo_subset_Icc_self hx)))
      simp only [Pi.neg_apply] at h1
      linarith [hR r s hr.1 hsr hs.2]
  have hsub : Icc b (b + 1) ⊆ Icc a (a + L) := Icc_subset_Icc hab hbL
  have hfb : IntervalIntegrable f volume b (b + 1) :=
    (uIcc_of_le (by linarith : b ≤ b + 1) ▸ hfc.mono hsub).intervalIntegrable
  have h1 (r) (hr : r ∈ Icc a (a + L)) :
      f r ≤ (∫ s in b..b + 1, f s) + ∫ r in a..a + L, φ r := by
    have h2 := integral_mono_on (by linarith : b ≤ b + 1) intervalIntegrable_const
      (hfb.add intervalIntegrable_const) fun s hs => key r hr s (hsub hs)
    rw [integral_add hfb intervalIntegrable_const] at h2
    simpa using h2
  have h2 := integral_mono_on hJ (hI hfc) intervalIntegrable_const h1
  rw [intervalIntegral.integral_const, hφ, integral_add ((hI hfc).const_mul _)
    ((hI hg).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  simp only [add_sub_cancel_left, smul_eq_mul] at h2
  have h3 : L * ((∫ s in b..b + 1, f s) + ((2 * L)⁻¹ * (∫ r in a..a + L, f r) +
      2 * L * ∫ r in a..a + L, g r)) = L * (∫ s in b..b + 1, f s) +
        1 / 2 * (∫ r in a..a + L, f r) + 2 * L ^ 2 * ∫ r in a..a + L, g r := by
    field_simp
    ring
  linarith

/-- The same with the time counted up to a sign. -/
private theorem lintegral_le_of_hasDerivAt {f f' g : ℝ → ℝ} {σ a b L : ℝ} (hσ : σ * σ = 1)
    (hab : a ≤ b) (hbL : b + 1 ≤ a + L) (hf : ∀ s, σ * s ∈ Icc a (a + L) → HasDerivAt f (f' s) s)
    (hg : ContinuousOn g {s | σ * s ∈ Icc a (a + L)}) (h0 : ∀ s, 0 ≤ f s) (h0' : ∀ s, 0 ≤ g s)
    (h : ∀ s, σ * s ∈ Icc a (a + L) → |f' s| ≤ (2 * L)⁻¹ * f s + 2 * L * g s) :
    ∫⁻ s in {s | σ * s ∈ Ioc a (a + L)}, .ofReal (f s) ≤
      .ofReal (2 * L) * (∫⁻ s in {s | σ * s ∈ Ioc b (b + 1)}, .ofReal (f s)) +
        .ofReal (4 * L ^ 2) * ∫⁻ s in {s | σ * s ∈ Ioc a (a + L)}, .ofReal (g s) := by
  have hL : 0 < L := by linarith
  have hJ : a ≤ a + L := by linarith
  have hσσ (r : ℝ) : σ * (σ * r) = r := by rw [← mul_assoc, hσ, one_mul]
  have hmp : MeasurePreserving fun t : ℝ => σ * t := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · simp only [one_mul]
      exact .id _
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hem : MeasurableEmbedding fun t : ℝ => σ * t :=
    (Homeomorph.mulLeft₀ σ (left_ne_zero_of_mul_eq_one hσ)).measurableEmbedding
  have hfr : ∀ r ∈ Icc a (a + L), HasDerivAt (fun r => f (σ * r)) (σ * f' (σ * r)) r :=
    fun r hr => (HasDerivAt.comp (h₂ := f) (h := fun r => σ * r) r (hf (σ * r) (by rwa [hσσ]))
      ((hasDerivAt_id r).const_mul σ)).congr_deriv (by ring)
  have hgr : ContinuousOn (fun r => g (σ * r)) (Icc a (a + L)) :=
    hg.comp (by fun_prop) fun r hr => by
      show σ * (σ * r) ∈ Icc a (a + L)
      rwa [hσσ]
  have hfc : ContinuousOn (fun r => f (σ * r)) (Icc a (a + L)) := fun r hr =>
    (hfr r hr).continuousAt.continuousWithinAt
  have hI {u : ℝ → ℝ} (hu0 : ∀ s, 0 ≤ u s) {c d : ℝ} (hcd : c ≤ d)
      (hu : ContinuousOn (fun r => u (σ * r)) (Icc c d)) :
      ∫⁻ s in {s | σ * s ∈ Ioc c d}, .ofReal (u s) = .ofReal (∫ r in c..d, u (σ * r)) := by
    have h1 := hmp.setLIntegral_comp_preimage_emb hem (fun r => .ofReal (u (σ * r))) (Ioc c d)
    simp only [hσσ] at h1
    rw [intervalIntegral.integral_of_le hcd, ofReal_integral_eq_lintegral_ofReal
      (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun r => hu0 _)]
    exact h1
  rw [hI h0 hJ hfc, hI h0 (by linarith) (hfc.mono (Icc_subset_Icc hab hbL)), hI h0' hJ hgr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add]
  · refine ENNReal.ofReal_le_ofReal (integral_le_of_hasDerivAt hab hbL hfr hgr (fun r => h0 _)
      (fun r => h0' _) fun r hr => ?_)
    have h1 : |σ| = 1 := by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul]
    exact h _ (by rwa [hσσ])
  · exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun r _ => h0 _)
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hJ fun r _ => h0' _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)}

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {φ : M → ℍ[ℝ]}
  {e : T.End J} {F' : QuaternionBundle e.frame} {a b L : ℝ} {C : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- Test sections on a line of an end. -/
private theorem lintegral_line_le (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map)
    (hφ : F.IsTest φ) (hA : F.IsConnection A) (ha : 0 < a) (hab : a ≤ b) (hbL : b + 1 ≤ a + L)
    (y : e.Slice) : ∫⁻ s in {s | e.sign * s ∈ Ioc a (a + L)}, ‖φ (e.map (s, y))‖ₑ ^ 2 ≤
      .ofReal (2 * L) * (∫⁻ s in {s | e.sign * s ∈ Ioc b (b + 1)}, ‖φ (e.map (s, y))‖ₑ ^ 2) +
        .ofReal (4 * L ^ 2) *
          ∫⁻ s in {s | e.sign * s ∈ Ioc a (a + L)}, ‖F.covForm A φ (e.map (s, y))‖ₑ ^ 2 := by
  have hL : 0 < L := by linarith
  have hs (s : ℝ) (hs : e.sign * s ∈ Icc a (a + L)) : (s, y) ∈ e.map.source :=
    (e.mem_source_map _).2 (ha.trans_le hs.1)
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine lintegral_le_of_hasDerivAt (f := fun s => ‖φ (e.map (s, y))‖ ^ 2)
    (g := fun s => ‖F.covForm A φ (e.map (s, y))‖ ^ 2)
    (f' := fun s => 2 * ⟪φ (e.map (s, y)), F.deriv 0 φ (e.map (s, y))⟫)
    e.sign_mul_self hab hbL (fun s h => ?_) ?_ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    fun s h => ?_
  · have h1 := MetricBundle.hasDerivAt_cylinder (F := F'.toMetricBundle) (p := (s, y))
      ((hF.isDiffAt_comp_iff (hs s h)).2 (hφ.isSmooth.isDiffAt _))
    exact (h1.congr_deriv (hF.deriv_comp (hs s h) (hφ.isSmooth.isDiffAt _) 0)).norm_sq
  · have h1 : Continuous fun x => ‖F.covForm A φ x‖ ^ 2 := by
      rw [← gradient_recentre hA.1]
      exact (MetricBundle.isSmooth_gradient (F := (F.recentre hA.1).toMetricBundle)
        hφ.isSmooth).continuous_norm.pow 2
    exact h1.comp_continuousOn (e.map.continuousOn.comp (by fun_prop) hs)
  · have h1 := F.abs_inner_deriv_le φ (i := 0) (hA.2 (e.map (s, y)) 0)
    have h2 := PiLp.norm_apply_le (F.covForm A φ (e.map (s, y))) 0
    rw [abs_norm] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    rw [abs_mul, abs_two]
    have h4 := sq_nonneg (‖φ (e.map (s, y))‖ - 2 * L * ‖F.covForm A φ (e.map (s, y))‖)
    have h5 : (2 * L)⁻¹ * ‖φ (e.map (s, y))‖ ^ 2 + 2 * L * ‖F.covForm A φ (e.map (s, y))‖ ^ 2 =
        (2 * L)⁻¹ * (‖φ (e.map (s, y))‖ - 2 * L * ‖F.covForm A φ (e.map (s, y))‖) ^ 2 +
          2 * (‖φ (e.map (s, y))‖ * ‖F.covForm A φ (e.map (s, y))‖) := by
      field_simp
      ring
    rw [h5]
    have h6 : 0 ≤ (2 * L)⁻¹ := by positivity
    nlinarith [mul_nonneg h6 h4]

/-- Test sections on a piece of an end on which the slices have a gap at some time. -/
private theorem lintegral_piece_le [BoundarylessManifold I M] [T2Space M]
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map)
    (hφ : F.IsTest φ) (hA : F.IsConnection A) (ha : 0 < a) (hab : a ≤ b) (hbL : b + 1 ≤ a + L)
    (hC : ∀ s, e.sign * s ∈ Icc b (b + 1) →
      F'.HasGap (fun y => toLp 2 fun j => A (e.map (s, y)) j.succ) C) :
    ∫⁻ s in {s | e.sign * s ∈ Ioc a (a + L)}, ∫⁻ y, ‖φ (e.map (s, y))‖ₑ ^ 2 ∂e.frame.volume ≤
      (.ofReal (2 * L) * (C ^ 2 : ℝ≥0) + .ofReal (4 * L ^ 2)) *
        ∫⁻ s in {s | e.sign * s ∈ Ioc a (a + L)},
          ∫⁻ y, ‖F.covForm A φ (e.map (s, y))‖ₑ ^ 2 ∂e.frame.volume := by
  have hS (s : ℝ) (hs : s ∈ {s | e.sign * s ∈ Ioc a (a + L)}) : 0 < e.sign * s := ha.trans hs.1
  have hS' (s : ℝ) (hs : s ∈ {s | e.sign * s ∈ Ioc b (b + 1)}) : 0 < e.sign * s :=
    (ha.trans_le hab).trans hs.1
  have h1 : AEMeasurable (fun x => ‖φ x‖ₑ ^ 2) T.volume := (hφ.memLp 2).1.enorm.pow_const 2
  have h2 : AEMeasurable (fun x => ‖F.covForm A φ x‖ₑ ^ 2) T.volume :=
    (hφ.memLp_covForm (fun K hK => hA.1.memLp_restrict ∞ hK) 2).1.enorm.pow_const 2
  have h3 := e.aemeasurable_comp hS' h1
  rw [lintegral_lintegral_swap (f := fun s y => ‖φ (e.map (s, y))‖ₑ ^ 2)
    (e.aemeasurable_comp hS h1)]
  refine (lintegral_mono fun y => lintegral_line_le hF hφ hA ha hab hbL y).trans ?_
  rw [lintegral_add_left' (h3.lintegral_prod_left'.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_lintegral_swap (f := fun s y => ‖φ (e.map (s, y))‖ₑ ^ 2) h3,
    ← lintegral_lintegral_swap (f := fun s y => ‖F.covForm A φ (e.map (s, y))‖ₑ ^ 2)
      (e.aemeasurable_comp hS h2), add_mul, mul_assoc]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  refine (setLIntegral_mono' (measurable_const_mul e.sign measurableSet_Ioc) fun s hs =>
    (hC s ⟨hs.1.le, hs.2⟩).lintegral_slice_le hF (hS' s hs) hφ).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact mul_le_mul' le_rfl (lintegral_mono_set fun s hs => Ioc_subset_Ioc hab hbL hs)

end QuaternionBundle

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- A part of the manifold which contains a point of an end contains points far out. -/
theorem IsEndSystem.exists_lt_of_exists (h : IsEndSystem τ Φ) {U : Set M} (hU : IsClopen U)
    (hU0 : ∃ x ∈ U, 0 < τ x) (t : ℝ) : ∃ x ∈ U, t < τ x := by
  obtain ⟨_, hx, hx0⟩ := hU0
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := h.exists_map_eq hx0
  have hσ (r : ℝ) : (Φ k).sign * ((Φ k).sign * r) = r := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have hr {r : ℝ} (hr : 0 < r) : ((Φ k).sign * r, y) ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map _).2 (by rwa [hσ])
  have h1 : IsPreconnected ((fun r => (Φ k).map ((Φ k).sign * r, y)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ ((Φ k).map.continuousOn.comp (by fun_prop) fun r => hr)
  have h2 := h1.subset_isClopen hU ⟨_, ⟨_, ((Φ k).mem_source_map _).1 hp, by simp only [hσ]⟩, hx⟩
  refine ⟨_, h2 ⟨max t 0 + 1, mem_Ioi.2 (by positivity), rfl⟩, ?_⟩
  rw [h.apply_map k _ (hr (by positivity)), hσ]
  linarith [le_max_left t 0]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Gaps at some times**: a connection on a manifold with ends has a gap if its slices have one at
some time of each interval of a given length. -/
theorem IsEndSystem.exists_hasGap_of_frequent [Countable κ] (h : IsEndSystem τ Φ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) (ℓ : ℝ) :
    ∃ D : ℝ≥0, ∀ (F : QuaternionBundle T) (F' : ∀ k, QuaternionBundle (Φ k).frame),
      (∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) →
      ∀ (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (C : ℝ≥0), F.IsConnection A →
        (∀ k, ∀ a, t ≤ a → ∃ b ∈ Icc a (a + ℓ), ∀ s, (Φ k).sign * s ∈ Icc b (b + 1) →
          (F' k).HasGap (fun y => toLp 2 fun j => A ((Φ k).map (s, y)) j.succ) C) →
        F.HasGap A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := h.exists_hasGap_of_forall (t := t + 1) (by positivity) fun U hU hU0 => by
    obtain ⟨x, hx, hx0⟩ := ht U hU hU0
    exact h.exists_lt_of_exists hU ⟨x, hx, by linarith⟩ _
  set L : ℝ≥0 := ℓ.toNNReal + 1
  have hL : ℓ + 1 ≤ L := add_le_add (Real.le_coe_toNNReal ℓ) le_rfl
  have hL1 : 1 ≤ L := le_add_of_nonneg_left zero_le
  refine ⟨D * (1 + 2 * L), fun F F' hF A C hA hC => (hD F A (2 * L * (1 + C)) hA fun φ hφ k =>
    ?_).mono ?_⟩
  · -- pieces of the length `L`
    set c : ℕ → ℝ := fun j => t + 1 + j * L with hc
    have hcL (j : ℕ) : c (j + 1) = c j + L := by
      simp only [hc]
      push_cast
      ring
    have hc0 (j : ℕ) : t + 1 ≤ c j := le_add_of_nonneg_right (by positivity)
    have hmono : Monotone c := monotone_nat_of_le_succ fun j => by
      rw [hcL]
      exact le_add_of_nonneg_right L.coe_nonneg
    set S : ℕ → Set ℝ := fun j => {s | (Φ k).sign * s ∈ Ioc (c j) (c (j + 1))}
    have hS (j : ℕ) : ∫⁻ s in S j, ∫⁻ y, ‖φ ((Φ k).map (s, y))‖ₑ ^ 2 ∂(Φ k).frame.volume ≤
        ((2 * L * (1 + C)) ^ 2 : ℝ≥0) * ∫⁻ s in S j,
          ∫⁻ y, ‖F.covForm A φ ((Φ k).map (s, y))‖ₑ ^ 2 ∂(Φ k).frame.volume := by
      obtain ⟨b, hb, hbC⟩ := hC k (c j) (by linarith [hc0 j])
      simp only [S, hcL]
      refine (QuaternionBundle.lintegral_piece_le (hF k) hφ hA (by linarith [hc0 j]) hb.1
        (by linarith [hb.2]) hbC).trans (mul_le_mul' ?_ le_rfl)
      rw [← ENNReal.ofReal_coe_nnreal (p := C ^ 2), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      have h1 : (1 : ℝ) ≤ L := hL1
      nlinarith [sq_nonneg (C : ℝ), C.coe_nonneg, mul_nonneg (sq_nonneg (L : ℝ)) C.coe_nonneg,
        mul_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.2 h1)) (sq_nonneg (C : ℝ))]
    have hd : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
      (hmono.pairwise_disjoint_on_Ioc_succ hij).preimage _
    have hcov : {s | t + 1 < (Φ k).sign * s} ⊆ ⋃ j, S j := fun s hs => by
      obtain ⟨m, hm⟩ := exists_nat_ge ((Φ k).sign * s - (t + 1))
      have h1 := Ioc_subset_biUnion_Ioc m c (show (Φ k).sign * s ∈ Ioc (c 0) (c m) from
        ⟨by simpa [hc] using hs, by
          have h2 : (m : ℝ) ≤ m * L := le_mul_of_one_le_right (by positivity) hL1
          simp only [hc]
          linarith⟩)
      simp only [mem_iUnion] at h1 ⊢
      exact h1.imp fun j hj => hj.2
    refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans
      ((ENNReal.tsum_le_tsum hS).trans ?_))
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (s := S)
      (fun j => measurable_const_mul (Φ k).sign measurableSet_Ioc) hd]
    exact mul_le_mul' le_rfl (lintegral_mono_set (iUnion_subset fun j s hs =>
      (hc0 j).trans_lt hs.1))
  · rw [mul_assoc D]
    refine mul_le_mul' le_rfl ?_
    rw [add_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl

end FurtherProofs.InstantonKnot
