/-
The limit of gradient lines which are held at their limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldDecay
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SliceSeparation
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietEnd

/-!
# The limit of held gradient lines

A held gradient line which comes with little energy from the infinite past comes exponentially from
a connection.  If it is near a given connection in square mean, in gauges which may depend on the
time, then this connection is its limit, in one gauge.

## Main results

* `FurtherProofs.PropertyP.HasFlatLevels.exists_near_end`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField starCurvature
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {P : PerturbationFamily e} {π : P.Element} {q : G → ℍ[ℝ]} {m δ d : ℝ}
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [Finite G]

/-- **Held lines which come with little energy** come exponentially from the connection to which
they are near in square mean. -/
theorem HasFlatLevels.exists_near_end (hl : HasFlatLevels e q d) (hd : 0 < d)
    (hc : HasCommutingHarmonicForms e q) (ht : IsTwist e.toFun q) (hπ : IsHighest π q m δ)
    (N : ℕ → ℝ) :
    ∃ r > 0, ∀ ζ > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C →
      (∃ k₀, ∀ᶠ t in atBot, k t = k₀) →
      (∀ a, ∫ s in Icc a b, l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε) →
      ∀ γ, IsConnection (𝓡 3) q γ → (∀ η : ℝ≥0, 0 < η → ∃ᶠ t in atBot, ∃ u ∈ gaugeGroup (𝓡 3) q,
        ∀ i, eLpNorm (gaugeTransform e.toFun u (C t) i - γ i) 2 (frameVolume e.toFun) ≤ η) →
      ∃ w ∈ gaugeGroup (𝓡 3) q, ∀ t ≤ b - 3, ∀ i y,
        ‖formVelocity C t i y‖ ≤ ζ * Real.exp (-r * (b - t)) ∧
          ‖gaugeTransform e.toFun w (C t) i y - γ i y‖ ≤ ζ * Real.exp (-r * (b - t)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨r, hr, hdec⟩ := hl.exists_velocity_decay hd hc ht hπ N
  refine ⟨r, hr, fun ζ hζ => ?_⟩
  set K := min ζ (ζ * r)
  have hK : 0 < K := by positivity
  obtain ⟨ε, hε, κ₀, hκ₀, hdec⟩ := hdec K hK
  refine ⟨ε, hε, κ₀, hκ₀, fun κ hκ k b C h hk hE γ hγ hnear => ?_⟩
  have hC := h.isConnectionPath
  have hC' := fun t => (hC.isConnection t).closed
  have hV := hdec κ hκ k b C h hE
  -- the limit
  obtain ⟨k₀, hk₀⟩ := hk
  obtain ⟨a, ha⟩ := eventually_atBot.1 hk₀
  obtain ⟨B, hB⟩ := exists_jet_bound P (P.norm (k₀ • π)) K 2 (δ := 1 / 2) (by norm_num)
  set b' := min a (b - 3) - 3
  have hb'a : b' + 3 ≤ a := by
    simp only [b', sub_add_cancel]
    exact min_le_left _ _
  have hb'b : b' + 3 ≤ b - 3 := by
    simp only [b', sub_add_cancel]
    exact min_le_right _ _
  have hflow : ∀ t ≤ b' + 3, formVelocity C t = vectorField P (k₀ • π) (C t) := fun t ht => by
    rw [h.formVelocity_eq t (by linarith), ha t (by linarith)]
  have hjets := exists_jets_decay_atBot hC.contMDiff hC' (b := b') hr (mul_nonneg hK.le
    (Real.exp_pos (-r * (b - b' - 1))).le) (B := B)
    (fun t htb => by
      obtain ⟨g, hg, hg'⟩ := hB (k₀ • π) le_rfl C hC.contMDiff hC' (t - 1 / 2) (t + 3 / 2)
        (by linarith) fun s hs => ⟨hflow s (by linarith [hs.2]), fun i y =>
          (hV s (by linarith [hs.2]) i y).trans
            (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 (by nlinarith [hs.2])))⟩
      exact ⟨g, hg, fun s hs => hg' s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    fun t htb i y => (hV t (by linarith) i y).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring)
  obtain ⟨β, hβ, hend⟩ := exists_end_atBot_of_decay (P := P) (π := k₀ • π) hC.contMDiff hC'
    (b := b') (δ := r / 12) (by positivity) (fun t htb => hflow t (by linarith)) hjets
  have hunif : ∀ η > 0, ∀ᶠ t in atBot, ∀ i y, ‖C t i y - β i y‖ ≤ η := fun η hη =>
    eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hend hη
  have hlim : ∀ i y, Tendsto (fun t => C t i y) atBot (𝓝 (β i y)) := fun i y =>
    Metric.tendsto_nhds.2 fun η hη => (hunif _ (half_pos hη)).mono fun t htb => by
      rw [dist_eq_norm]
      exact (htb i y).trans_lt (half_lt_self hη)
  have hβq : IsConnection (𝓡 3) q β := fun i => ⟨(hβ.1 i).1, (hβ.1 i).2, fun g y =>
    tendsto_nhds_unique (hlim i (g • y)) ((((hlim i y).const_mul (q g)).mul_const (q g)⁻¹).congr
      fun t => ((hC.isConnection t i).2.2 g y).symm)⟩
  -- the gauge
  obtain ⟨w, hw, hwγ⟩ : IsGaugeEquivalent e.toFun q β γ := by
    by_contra hne
    obtain ⟨η, hη, hsep⟩ := exists_lt_eLpNorm_gaugeTransform_sub e.isFrame ht hβq hγ hne
    set V := ((frameVolume e.toFun) univ ^ (2 : ℝ≥0∞).toReal⁻¹).toNNReal
    have hV' : (frameVolume e.toFun) univ ^ (2 : ℝ≥0∞).toReal⁻¹ = V := (ENNReal.coe_toNNReal
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))).symm
    obtain ⟨t, ⟨u, hu, hut⟩, hβt⟩ := ((hnear (η / 2) (by positivity)).and_eventually
      (hunif (η / 2 / (V + 1)) (by positivity))).exists
    obtain ⟨i, hi⟩ := hsep u hu
    refine hi.not_ge ?_
    have h1 : gaugeTransform e.toFun u β i - γ i =
        (gaugeTransform e.toFun u β i - gaugeTransform e.toFun u (C t) i) +
          (gaugeTransform e.toFun u (C t) i - γ i) := (sub_add_sub_cancel _ _ _).symm
    have hcon := fun {X : Form M} (hX : IsConnection (𝓡 3) q X) =>
      (hX.gaugeTransform ht e.isFrame hu i).1.continuous
    rw [h1]
    refine (eLpNorm_add_le ((hcon hβq).sub (hcon (hC.isConnection t))).aestronglyMeasurable
      ((hcon (hC.isConnection t)).sub (hγ i).1.continuous).aestronglyMeasurable one_le_two).trans
        ((add_le_add ?_ (hut i)).trans_eq (b := ((η / 2 : ℝ≥0) : ℝ≥0∞) + (η / 2 : ℝ≥0)) (by
          rw [← ENNReal.coe_add, add_halves]))
    refine (eLpNorm_le_of_ae_bound (C := η / 2 / (V + 1)) (ae_of_all _ fun y => ?_)).trans ?_
    · have h2 : (gaugeTransform e.toFun u β i - gaugeTransform e.toFun u (C t) i) y =
          (u y)⁻¹ * (β i y - C t i y) * u y := by
        simp only [Pi.sub_apply, gaugeTransform, mul_sub, sub_mul]
        abel
      rw [h2, norm_mul, norm_mul, norm_inv, hu.2.1, inv_one, one_mul, mul_one, norm_sub_rev]
      exact hβt i y
    · rw [hV', show ((η : ℝ) / 2 / (V + 1)) = ((η / 2 / (V + 1) : ℝ≥0) : ℝ) by push_cast; rfl,
        ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc']
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      rw [mul_comm]
      gcongr
      exact le_self_add
  refine ⟨w, hw, fun t htb i y => ⟨(hV t htb i y).trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Real.exp_pos _).le), ?_⟩⟩
  have h1 : ‖C t i y - β i y‖ ≤ K / r * Real.exp (-r * (b - t)) :=
    le_of_tendsto ((hlim i y).const_sub (C t i y)).norm ((eventually_le_atBot t).mono fun p hp =>
      norm_sub_le_of_exp_growth hr hp (fun s _ => hasDerivAt_formVelocity hC.contMDiff s i y)
        fun s hs => hV s (hs.2.trans htb) i y)
  have h2 : gaugeTransform e.toFun w (C t) i y - γ i y = (w y)⁻¹ * (C t i y - β i y) * w y := by
    rw [← hwγ]
    simp only [gaugeTransform, mul_sub, sub_mul]
    abel
  rw [h2, norm_mul, norm_mul, norm_inv, hw.2.1, inv_one, one_mul, mul_one]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [div_le_iff₀ hr]
  exact min_le_right _ _

end FurtherProofs.PropertyP
