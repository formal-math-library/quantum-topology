/-
The levels of gradient lines which are held at their limit.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.Descent

/-!
# The levels of held gradient lines

The height of a held gradient line has a limit in the infinite past.  Where the line has little
energy, its height is near the level of a flat connection, and the difference is bounded by the
square mean of the velocity.

## Main results

* `FurtherProofs.PropertyP.IsHeldLine.exists_tendsto_lineHeight`: the limit of the height.
* `FurtherProofs.PropertyP.HasCommutingHarmonicForms.exists_near_level`: the levels.
* `FurtherProofs.PropertyP.exists_slow_of_isHeldLine`: little energy makes a held line slow.
* `FurtherProofs.PropertyP.IsHeldLine.tendsto_energy`: a held line comes to rest.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField starCurvature
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {P : PerturbationFamily e} {π : P.Element} {q : G → ℍ[ℝ]} {m δ : ℝ}

/-- The values of a perturbation are bounded. -/
theorem exists_sub_eval_le (π : P.Element) (m : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ A, InstantonFloer.Closed.IsConnection A → m - P.eval π A ≤ W := by
  obtain ⟨K, hK⟩ := P.exists_abs_eval_le
  refine ⟨|m| + |K * P.norm π|, by positivity, fun A hA => ?_⟩
  linarith [le_abs_self m, (abs_le.1 (hK π A hA)).1, le_abs_self (K * P.norm π)]

variable [CompactSpace M] [T2Space M]

/-- **The height has a limit** in the infinite past. -/
theorem IsHeldLine.exists_tendsto_lineHeight {N : ℕ → ℝ} {κ : ℝ} {k : ℝ → ℝ} {b : ℝ}
    {C : ℝ → Form M} (h : IsHeldLine π q N κ m k b C) (hπ : IsHighest π q m δ) :
    ∃ L, Tendsto (lineHeight π m k C) atBot (𝓝 L) ∧ ∀ t < b, L ≤ lineHeight π m k C t := by
  obtain ⟨W, hW0, hW⟩ := exists_sub_eval_le π m
  obtain ⟨E, hE⟩ := h.exists_energy_le
  have hmono : ∀ s t, s ≤ t → t < b → lineHeight π m k C s ≤ lineHeight π m k C t :=
    fun s t hst ht => sub_nonneg.1 ((integral_nonneg fun r => l2Inner_self_nonneg _).trans
      (h.integral_le_sub hπ hst ht))
  set f : ℝ → ℝ := fun t => lineHeight π m k C (min t (b - 1))
  have hf : Monotone f := fun s t hst => hmono _ _ (min_le_min_right _ hst)
    ((min_le_right _ _).trans_lt (sub_one_lt b))
  have hbdd : BddBelow (range f) := by
    refine ⟨lineHeight π m k C (b - 1) - (E + κ * W), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := h.sub_le_integral hW0 (fun A hA => hW A hA.closed) (min_le_right t (b - 1))
      (sub_one_lt b)
    have h2 := (setIntegral_mono_set (h.continuous_energy.integrableOn_Icc (a := min t (b - 1)))
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc le_rfl
        (sub_one_lt b).le).eventuallyLE).trans (hE (min t (b - 1)))
    linarith
  have h1 := tendsto_atBot_ciInf hf hbdd
  have h2 : f =ᶠ[atBot] lineHeight π m k C := by
    filter_upwards [eventually_le_atBot (b - 1)] with t ht
    simp only [f, min_eq_left ht]
  refine ⟨_, h1.congr' h2, fun t ht => ?_⟩
  refine (ciInf_le hbdd (min t (b - 1))).trans (hmono _ _ ?_ ht)
  exact (min_le_left _ _).trans (min_le_left _ _)

omit [CompactSpace M] [T2Space M] in
/-- The derivatives of a multiple of a perturbation. -/
theorem norm_iteratedDeriv_smul_le {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {N : ℕ → ℝ}
    (hN : ∀ j t, |iteratedDeriv j k t| ≤ N j) (π : P.Element) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun t => k t • π) t‖ ≤ N j * ‖π‖ := by
  rw [iteratedDeriv_smul_const (hk.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hN j t) (norm_nonneg π)

omit [CompactSpace M] [T2Space M] in
/-- The curvature of a held line. -/
theorem IsHeldLine.starCurvature_eq {N : ℕ → ℝ} {κ : ℝ} {k : ℝ → ℝ} {b : ℝ} {C : ℝ → Form M}
    (h : IsHeldLine π q N κ m k b C) {t : ℝ} (ht : t < b) :
    starCurvature e (C t) = formVelocity C t + -(k t • P.gradient π (C t)) := by
  rw [h.formVelocity_eq t ht, vectorField,
    gradient_smul_element P _ _ (h.isConnectionPath.isConnection t).closed, add_neg_cancel_right]

omit [T2Space M] in
/-- The square mean of the curvature of a held line. -/
theorem IsHeldLine.l2Inner_starCurvature_le {N : ℕ → ℝ} {κ : ℝ} {k : ℝ → ℝ} {b : ℝ}
    {C : ℝ → Form M} (h : IsHeldLine π q N κ m k b C) (hπ : IsHighest π q m δ) {t : ℝ}
    (ht : t < b) : l2Inner e (starCurvature e (C t)) (starCurvature e (C t)) ≤
      2 * l2Inner e (formVelocity C t) (formVelocity C t) +
        2 * (κ * |δ| * (k t * (m - P.eval π (C t)))) := by
  have hC := h.isConnectionPath
  have hC' := fun t => (hC.isConnection t).closed
  have hk := h.mem_Icc t
  have hw := sub_nonneg.2 (hπ.eval_le (hC.isConnection t))
  have h1 := l2Inner_add_self_le (e := e) (y := formVelocity C t)
    (z := -(k t • P.gradient π (C t)))
    (fun i => (isConnection_formVelocity hC.contMDiff hC' t i).1.continuous)
    fun i => ((P.isConnection_gradient π (hC' t) i).1.continuous.const_smul (k t)).neg
  rw [← h.starCurvature_eq ht] at h1
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  have h2 : l2Inner e (-(k t • P.gradient π (C t))) (-(k t • P.gradient π (C t))) =
      k t * (k t * l2Inner e (P.gradient π (C t)) (P.gradient π (C t))) := by
    simp only [l2Inner, Pi.neg_apply, Pi.smul_apply, inner_neg_neg, real_inner_smul_left,
      real_inner_smul_right, ← Finset.mul_sum, integral_const_mul]
  have h3 : l2Inner e (P.gradient π (C t)) (P.gradient π (C t)) ≤ |δ| * (m - P.eval π (C t)) :=
    (hπ.l2Inner_le (hC.isConnection t)).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) hw)
  rw [h2]
  calc k t * (k t * l2Inner e (P.gradient π (C t)) (P.gradient π (C t)))
      ≤ κ * (k t * (|δ| * (m - P.eval π (C t)))) :=
        mul_le_mul hk.2 (mul_le_mul_of_nonneg_left h3 hk.1)
          (mul_nonneg hk.1 (l2Inner_self_nonneg _)) (hk.1.trans hk.2)
    _ = _ := by ring

variable [ConnectedSpace M] [Finite G]

/-- Held lines are near flat connections at times of little energy. -/
theorem HasCommutingHarmonicForms.exists_flat_of_quiet (hc : HasCommutingHarmonicForms e q)
    (ht : IsTwist e.toFun q) (π : P.Element) (m : ℝ) (N : ℕ → ℝ) :
    ∃ K > 0, ∀ r > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C →
      ∀ t ≤ b - 1,
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε →
          (∀ i y, ‖starCurvature e (C t) i y‖ ≤ r) ∧ ∃ a, IsConnection (𝓡 3) q a ∧
            starCurvature e a = 0 ∧ |chernSimons e (C t) - chernSimons e a| ≤
              K * l2Inner e (starCurvature e (C t)) (starCurvature e (C t)) := by
  obtain ⟨G₀, hG₀⟩ := P.exists_norm_gradient_le
  obtain ⟨ε₁, hε₁, C₁, hC₁, hslow⟩ := exists_slow_of_moving P fun j => N j * ‖π‖
  obtain ⟨B, hB⟩ := exists_jets_of_moving P (fun j => N j * ‖π‖) 1
  obtain ⟨η, hη, C₂, hC₂, hlev⟩ := hc.exists_flat_level ht fun w => B 0 w
  refine ⟨C₂, hC₂, fun r₀ hr₀ => ?_⟩
  set r := min η r₀
  have hr : 0 < r := by positivity
  set g := |G₀| * P.norm π
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hg : 0 ≤ g := by positivity
  set κ₀ := r / (2 * (g + 1))
  have hκ : 0 < κ₀ := by positivity
  have hκg : κ₀ * g ≤ r / 2 := by
    have h1 : κ₀ * (2 * (g + 1)) = r := by simp only [κ₀]; field_simp
    nlinarith
  set ε := min ε₁ (min 1 ((r / 2) ^ 10) / C₁)
  refine ⟨ε, by positivity, κ₀, hκ, fun κ hκ₀ k b C h t htb hE => ?_⟩
  have hC := h.isConnectionPath
  have hC' := fun t => (hC.isConnection t).closed
  have hflow : ∀ s ∈ Ioo (t - 1) (t + 1), formVelocity C s = vectorField P (k s • π) (C s) :=
    fun s hs => h.formVelocity_eq s (by linarith [hs.2])
  have hv : ∀ s, |s - t| ≤ 1 / 8 → ∀ i y, ‖formVelocity C s i y‖ ^ 10 ≤ min 1 ((r / 2) ^ 10) :=
    fun s hs i y => by
      refine (hslow _ (h.contDiff.smul contDiff_const)
        (norm_iteratedDeriv_smul_le h.contDiff h.abs_iteratedDeriv_le π) C hC.contMDiff hC' t ε
        (by positivity) (min_le_left _ _) hflow hE s hs i y).trans ?_
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le).trans_eq ?_
      field_simp
  obtain ⟨u, hu, hjet⟩ := hB _ (h.contDiff.smul contDiff_const)
    (norm_iteratedDeriv_smul_le h.contDiff h.abs_iteratedDeriv_le π) C hC.contMDiff hC' t
    (fun s hs => hflow s ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs i y =>
      (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 ((hv s (abs_le.2
        ⟨by linarith [hs.1], by linarith [hs.2]⟩) i y).trans (min_le_left _ _))
  have hk := h.mem_Icc t
  have hFr : ∀ i y, ‖starCurvature e (C t) i y‖ ≤ r := fun i y => by
    have h1 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1
      ((hv t (by norm_num) i y).trans (min_le_right _ _))
    have h2 : ‖k t • P.gradient π (C t) i y‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hk.1]
      exact (mul_le_mul (hk.2.trans hκ₀) ((hG₀ π _ (hC' t) i y).trans (mul_le_mul_of_nonneg_right
        (le_abs_self G₀) hn)) (norm_nonneg _) hκ.le).trans hκg
    rw [h.starCurvature_eq (by linarith)]
    refine (norm_add_le _ _).trans ?_
    rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact (add_le_add h1 h2).trans_eq (add_halves r)
  exact ⟨fun i y => (hFr i y).trans (min_le_right _ _), hlev (C t) (hC.isConnection t)
    ⟨u, hu, fun w i y => hjet t ⟨by linarith, by linarith⟩ 0 w i y⟩
    fun i y => (hFr i y).trans (min_le_left _ _)⟩

/-- **The levels at times of little energy.** -/
theorem HasCommutingHarmonicForms.exists_near_level (hc : HasCommutingHarmonicForms e q)
    (ht : IsTwist e.toFun q) (hπ : IsHighest π q m δ) (N : ℕ → ℝ) :
    ∃ K > 0, ∀ θ > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C →
      ∀ t ≤ b - 1,
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε →
          ∃ a, IsConnection (𝓡 3) q a ∧ starCurvature e a = 0 ∧
            |lineHeight π m k C t + 2 * Real.pi ^ 2 * chernSimons e a| ≤ θ ∧
            |lineHeight π m k C t + 2 * Real.pi ^ 2 * chernSimons e a| ≤
              K * (l2Inner e (formVelocity C t) (formVelocity C t) + (m - P.eval π (C t))) ∧
            lineHeight π m k C t + 2 * Real.pi ^ 2 * chernSimons e a ≤
              K * l2Inner e (formVelocity C t) (formVelocity C t) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨W, hW0, hW⟩ := exists_sub_eval_le π m
  obtain ⟨K, hK, hflat⟩ := hc.exists_flat_of_quiet ht π m N
  set V := (frameVolume e.toFun).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  set D := 2 * Real.pi ^ 2 * K with hD
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D + 2, by positivity, fun θ hθ => ?_⟩
  -- the size of the curvature
  set r := min 1 (θ / (2 * (D * (3 * V) + 1)))
  have hr : 0 < r := by positivity
  have hrθ : D * (3 * r * r * V) ≤ θ / 2 := by
    have h1 : r ≤ θ / (2 * (D * (3 * V) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : D * (3 * r * r * V) ≤ D * (3 * V) * r * 1 := by
      have h3 : 0 ≤ D * (3 * V) * r := by positivity
      calc D * (3 * r * r * V) = D * (3 * V) * r * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _) h3
    linarith
  obtain ⟨ε, hε, κ₁, hκ₁, hflat⟩ := hflat r hr
  set κ₀ := min (min 1 κ₁) (min (θ / (2 * (W + 1))) (1 / (2 * (D * |δ| + 1))))
  have hκ : 0 < κ₀ := by positivity
  have hκW : κ₀ * W ≤ θ / 2 := by
    have h1 : κ₀ ≤ θ / (2 * (W + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hκδ : 2 * (D * (κ₀ * |δ|)) ≤ 1 := by
    have h1 : κ₀ ≤ 1 / (2 * (D * |δ| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨ε, hε, κ₀, hκ, fun κ hκ₀ k b C h t htb hE => ?_⟩
  obtain ⟨hF, a, ha, ha0, hal⟩ := hflat κ
    (hκ₀.trans ((min_le_left _ _).trans (min_le_right _ _))) k b C h t htb hE
  have hk := h.mem_Icc t
  have hC := h.isConnectionPath.isConnection t
  have hw := sub_nonneg.2 (hπ.eval_le hC)
  have hf := h.l2Inner_starCurvature_le hπ (t := t) (by linarith)
  set f := l2Inner e (starCurvature e (C t)) (starCurvature e (C t))
  set v := l2Inner e (formVelocity C t) (formVelocity C t)
  set w := m - P.eval π (C t) with hw'
  have hv0 : 0 ≤ v := l2Inner_self_nonneg _
  have hkw0 := mul_nonneg hk.1 hw
  have hf1 : D * f ≤ θ / 2 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_l2Inner_le hr.le hF hF)) hD0.le).trans
      hrθ
  have hf2 : D * f ≤ 2 * (D * v) + k t * w := by
    have h1 : 2 * (D * (κ * |δ|)) ≤ 1 := le_trans (by gcongr) hκδ
    have h2 := mul_le_mul_of_nonneg_right h1 hkw0
    have h3 := mul_le_mul_of_nonneg_left hf hD0.le
    linarith
  have hkw : k t * w ≤ θ / 2 :=
    (mul_le_mul (hk.2.trans hκ₀) (hW _ hC.closed) hw hκ.le).trans hκW
  have hkw1 : k t * w ≤ 1 * w :=
    mul_le_mul_of_nonneg_right
      (hk.2.trans (hκ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))) hw
  have hl := abs_le.1 hal
  have hl1 := mul_le_mul_of_nonneg_left hl.1 (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
  have hl2 := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
  rw [mul_neg, ← mul_assoc, ← hD, mul_sub] at hl1
  rw [← mul_assoc, ← hD, mul_sub] at hl2
  have hDv : 0 ≤ D * v := by positivity
  have hDw : 0 ≤ D * w := by positivity
  have h1 : lineHeight π m k C t = -(2 * Real.pi ^ 2 * chernSimons e (C t)) - k t * w := rfl
  refine ⟨a, ha, ha0, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [h1] <;> linarith

omit [ConnectedSpace M] [Finite G] in
/-- **Slow held lines.** -/
theorem exists_slow_of_isHeldLine (π : P.Element) (m : ℝ) (N : ℕ → ℝ) : ∃ ε > 0, ∃ K > 0,
    ∀ κ k b C, IsHeldLine π q N κ m k b C → ∀ t ≤ b - 1, ∀ E, 0 < E → E ≤ ε →
      ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity C s) (formVelocity C s) ≤ E →
        ∀ s, |s - t| ≤ 1 / 8 → ∀ i y, ‖formVelocity C s i y‖ ^ 10 ≤ K * E := by
  obtain ⟨ε, hε, K, hK, hslow⟩ := exists_slow_of_moving P fun j => N j * ‖π‖
  refine ⟨ε, hε, K, hK, fun κ k b C h t htb E hE hEε hEt => hslow _
    (h.contDiff.smul contDiff_const)
    (norm_iteratedDeriv_smul_le h.contDiff h.abs_iteratedDeriv_le π) C h.isConnectionPath.contMDiff
    (fun t => (h.isConnectionPath.isConnection t).closed) t E hE hEε
    (fun s hs => h.formVelocity_eq s (by linarith [hs.2])) hEt⟩

omit [ConnectedSpace M] [Finite G] in
/-- A held line comes to rest in the infinite past. -/
theorem IsHeldLine.tendsto_energy {N : ℕ → ℝ} {κ : ℝ} {k : ℝ → ℝ} {b : ℝ} {C : ℝ → Form M}
    (h : IsHeldLine π q N κ m k b C) (hπ : IsHighest π q m δ) :
    Tendsto (fun t => l2Inner e (formVelocity C t) (formVelocity C t)) atBot (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨L, hL, -⟩ := h.exists_tendsto_lineHeight hπ
  obtain ⟨ε, hε, K, hK, hslow⟩ := exists_slow_of_isHeldLine (q := q) π m N
  set V := (frameVolume e.toFun).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ζ hζ => ?_
  set ρ := min 1 (ζ / (3 * V + 1) / 2)
  have hρ : 0 < ρ := by positivity
  have h1 : Tendsto (fun t => lineHeight π m k C (t + 1) - lineHeight π m k C (t - 1)) atBot
      (𝓝 0) := by
    have h2 := (hL.comp (tendsto_atBot_add_const_right _ (1 : ℝ) tendsto_id)).sub
      (hL.comp (tendsto_atBot_add_const_right _ (-1 : ℝ) tendsto_id))
    rw [sub_self] at h2
    exact h2
  filter_upwards [h1.eventually (ge_mem_nhds (show 0 < min ε (ρ ^ 10 / K) by positivity)),
    eventually_le_atBot (b - 2)] with t ht htb
  have h2 := hslow κ k b C h t (by linarith) _ (by positivity) (min_le_left _ _)
    ((h.integral_le_sub hπ (by linarith) (by linarith)).trans ht) t (by norm_num)
  have h3 : ∀ i y, ‖formVelocity C t i y‖ ≤ ρ := fun i y =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le (by norm_num)).1 ((h2 i y).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp)))
  rw [Real.dist_eq, sub_zero]
  refine (abs_l2Inner_le hρ.le h3 h3).trans_lt ?_
  have h4 : ρ ≤ ζ / (3 * V + 1) / 2 := min_le_right _ _
  have h5 : ρ * (3 * V + 1) ≤ ζ / 2 := by
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
    field_simp
  have h6 : 3 * ρ * ρ * V ≤ 3 * ρ * 1 * V := by
    have : ρ ≤ 1 := min_le_left _ _
    gcongr
  nlinarith

end FurtherProofs.PropertyP
