/-
Discs are bounded maps: their gradients are bounded at the scale.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Necks
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Discs are bounded maps

The energy of a disc is finite, so there is little of it near the punctures and near infinity.
Hence the gradient is bounded there, relative to the distance from the puncture.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.exists_isBoundedMap`,
  `KnotContact.Compactness.IsEndDisc.exists_isBoundedMap`: discs are bounded maps.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

open ScaledHalfPlane (scale scale_le uniqueDiffOn_upperHalf)

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target} {c : ι}
  {w : ℂ → Phase}

section

variable {Z : Finset ℝ} {e : ℝ → ι}

/-- A disc has finite energy. -/
theorem HasCylinderEnds.energy_ne_top (hw : HasCylinderEnds T L R V Z c e w)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) :
    T.energy upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w ≠ ⊤ := by
  rw [← T.energyMeasure_apply w hw.isOpen.measurableSet]
  refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
  rw [(hw.isEndDisc.energyMeasure_univ h hT).2]
  exact ENNReal.ofReal_ne_top

/-- **Discs are bounded maps.** -/
theorem HasCylinderEnds.exists_isBoundedMap (hw : HasCylinderEnds T L R V Z c e w)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) :
    ∃ C, IsBoundedMap L (insert (-Complex.I) (Z.image fun a : ℝ => (a : ℂ))) C w := by
  obtain ⟨ε, hε, C, hC⟩ := h.exists_hasGradientBound
  have hE := hw.energy_ne_top h hT
  set X : Finset ℂ := insert (-Complex.I) (Z.image fun a : ℝ => (a : ℂ)) with hX
  have hI : ∀ z ∈ upperHalf, z ≠ -Complex.I := fun z hz h => by
    have h1 : 0 ≤ z.im := hz
    norm_num [h] at h1
  have hXZ : ∀ z ∈ upperHalf, z ∉ X ↔ ∀ a ∈ Z, z ≠ (a : ℂ) := fun z hz => by
    simp [hX, hI z hz, eq_comm]
  have hXZ' : ∀ z ∈ upperHalf \ X, z ∈ {z : ℂ | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf :=
    fun z hz => ⟨(hXZ z hz.1).1 hz.2, hz.1⟩
  have hsI : ∀ z ∈ upperHalf, scale X z ≤ ‖z‖ + 1 := fun z hz => by
    refine (scale_le (Finset.mem_insert_self _ _) (hI z hz)).trans ((norm_sub_le _ _).trans_eq ?_)
    simp
  have hG := gradientSize_nonneg upperHalf w
  suffices H : ∃ m > 0, ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) →
      m * (scale X z * gradientSize upperHalf w z) ≤ 1 by
    obtain ⟨m, hm, hmG⟩ := H
    refine ⟨max R m⁻¹, hw.contDiffOn.mono hXZ', fun z hz => hw.mapsTo (hXZ' z hz),
      fun z hz => (hw.norm_le z (hXZ' z hz)).trans (le_max_left _ _), fun z hz => ?_,
      fun s hs => hw.boundary ⟨(hXZ s (by simp [upperHalf])).1 hs, ofReal_mem_frontier_upperHalf s⟩⟩
    refine le_trans ?_ (le_max_right _ _)
    rw [← one_div, le_div_iff₀' hm]
    exact hmG z hz.1 (hXZ' z hz).1
  refine Gluing.exists_forall_of_ends (fun m m' z hm h => (mul_le_mul_of_nonneg_right hm
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hG z))).trans h) ?_ ?_ ?_
  · intro a ha haZ
    have h1 : ContinuousWithinAt (gradientSize upperHalf w) upperHalf a :=
      (continuousOn_gradientSize hw.contDiffOn hw.isOpen uniqueDiffOn_upperHalf hw.mapsTo a
        ⟨haZ, ha⟩).mono_of_mem_nhdsWithin
          (inter_mem (mem_nhdsWithin_of_mem_nhds (hw.isOpen.mem_nhds haZ)) self_mem_nhdsWithin)
    have h2 := hG a
    refine ⟨((‖a‖ + 2) * (gradientSize upperHalf w a + 1))⁻¹, by positivity, ?_⟩
    filter_upwards [h1.eventually_le_const (lt_add_one _), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖a‖))] with z h3 hz h4
    rw [inv_mul_le_one₀ (by positivity)]
    exact mul_le_mul ((hsI z hz).trans (by linarith)) h3 (hG z) (by positivity)
  · intro a ha
    obtain ⟨r, hr, hrZ⟩ : ∃ r > 0, ball (a : ℂ) r \ {(a : ℂ)} ⊆ {z | ∀ b ∈ Z, z ≠ (b : ℂ)} := by
      have h1 : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), ∀ b ∈ Z.erase a, z ≠ (b : ℂ) :=
        (eventually_all_finset _).2 fun b hb => eventually_ne_nhds fun h =>
          Finset.ne_of_mem_erase hb (by exact_mod_cast h.symm)
      obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      refine ⟨r, hr, fun z hz b hb h => ?_⟩
      by_cases hba : b = a
      · exact hz.2 (by rw [h, hba]; rfl)
      · exact h2 z hz.1 b (Finset.mem_erase.2 ⟨hba, hb⟩) h
    obtain ⟨q, hq, hqr, hqE⟩ := Target.exists_energy_annulus_le hr (ne_top_of_le_ne_top hE
      (lintegral_mono_set (inter_subset_inter_left _ hrZ))) hε
    refine ⟨(|C| + 1)⁻¹, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (a : ℂ) (half_pos hq))] with z hz hzq
    have h0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    have h1 : ball z ‖z - a‖ ⊆ {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < q} := fun y hy => by
      have h2 := mem_ball_iff_norm.1 hy
      have h3 := mem_ball_iff_norm.1 hzq
      have h4 := norm_le_norm_add_norm_sub' (y - a) (z - a)
      have h5 := norm_sub_norm_le (z - a) (z - y)
      rw [sub_sub_sub_cancel_right] at h4
      rw [sub_sub_sub_cancel_left, norm_sub_rev z y] at h5
      exact ⟨by linarith, by linarith⟩
    have h2 := hC T hT w z _ hz.1 h0 (hw.toIsBoundedCurve.mono isOpen_ball
      (h1.trans (hqr.trans hrZ))) ((lintegral_mono_set (inter_subset_inter_left _ h1)).trans hqE)
    rw [inv_mul_le_one₀ (by positivity)]
    calc scale X z * gradientSize upperHalf w z ≤ ‖z - a‖ * (C / ‖z - a‖) :=
          mul_le_mul (scale_le (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)) hz.2) h2
            (hG z) h0.le
      _ = C := mul_div_cancel₀ _ h0.ne'
      _ ≤ |C| + 1 := (le_abs_self C).trans (by simp)
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ a ∈ Z, |a| ≤ ρ :=
      ((eventually_all_finset Z).2 fun a _ => eventually_ge_atTop |a|).exists
    have hsub (n : ℕ) : {z : ℂ | |ρ| + n < ‖z‖} ⊆ {z | ∀ a ∈ Z, z ≠ (a : ℂ)} :=
        fun z hz a ha h => by
      have h1 : |ρ| + n < ‖z‖ := hz
      rw [h, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hρ a ha, le_abs_self ρ, n.cast_nonneg (α := ℝ)]
    obtain ⟨n, hn⟩ := Target.exists_energy_le isClosed_upperHalf.measurableSet hE
      (s := fun n => {z : ℂ | |ρ| + n < ‖z‖}) (fun n => isOpen_lt continuous_const continuous_norm)
      (fun m n hmn z hz => (by simpa using hmn : |ρ| + (m : ℝ) ≤ |ρ| + n).trans_lt hz) (hsub 0)
      (eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        exact (mem_iInter.1 hz n).not_gt (hn.trans_le (by simp))) hε
    refine ⟨(4 * |C| + 1)⁻¹, by positivity, ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
      mem_inf_of_left (eventually_cobounded_le_norm (2 * (|ρ| + n) + 1))] with z hz hzn
    have h0 : 1 ≤ ‖z‖ := by linarith [abs_nonneg ρ, n.cast_nonneg (α := ℝ)]
    have h1 : ball z (‖z‖ / 2) ⊆ {z : ℂ | |ρ| + n < ‖z‖} := fun y hy => by
      have h2 := mem_ball_iff_norm'.1 hy
      have h3 := norm_sub_norm_le z y
      change |ρ| + n < ‖y‖
      linarith
    have h2 := hC T hT w z _ hz (by positivity) (hw.toIsBoundedCurve.mono isOpen_ball
      (h1.trans (hsub n))) ((lintegral_mono_set (inter_subset_inter_left _ h1)).trans hn)
    rw [inv_mul_le_one₀ (by positivity)]
    calc scale X z * gradientSize upperHalf w z ≤ 2 * ‖z‖ * (|C| / (‖z‖ / 2)) :=
          mul_le_mul ((hsI z hz).trans (by linarith)) (h2.trans (by gcongr; exact le_abs_self C))
            (hG z) (by positivity)
      _ = 4 * |C| := by
        field_simp
        ring
      _ ≤ 4 * |C| + 1 := by simp

end

theorem IsEndDisc.exists_isBoundedMap {k : ℕ} {b : Fin k → ℝ} {e : Fin k → ι}
    (hw : IsEndDisc T L R V b c e w) (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) :
    ∃ C, IsBoundedMap L (insert (-Complex.I) (Finset.univ.image fun i => (b i : ℂ))) C w := by
  obtain ⟨-, Z, e', hZ, -, hw⟩ := hw
  have h1 : Z = Finset.univ.image b := by
    rw [← Finset.coe_inj, ← hZ, Finset.coe_image, Finset.coe_univ, image_univ]
  have h2 := hw.exists_isBoundedMap h hT
  rwa [h1, Finset.image_image] at h2

end KnotContact.Compactness

end
