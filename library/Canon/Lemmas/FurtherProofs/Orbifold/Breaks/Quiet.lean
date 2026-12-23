/-
Solutions on a cylinder with little energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Decay
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Isolated
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NearCritical

/-!
# Quiet pieces of a cylinder

A solution with little energy between two times is near one critical class there, and its energy is
near these two times.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_gradient_le`: the gradient decays.
* `FurtherProofs.Orbifold.SliceDatum.exists_isNear_of_energy_le`: the class.
* `FurtherProofs.Orbifold.SliceDatum.exists_energy_le`: the energy decays.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.InstantonKnot (timeSlice)

open FurtherProofs.Orbifold.QuaternionBundle

/-- The integral of a function which decays into an interval. -/
private theorem integral_exp_le {a b c r : ℝ} (hc : 0 < c) :
    ∫ t in (a + r)..(b - r), (Real.exp (-c * (t - a)) + Real.exp (-c * (b - t))) ≤
      2 / c * Real.exp (-c * r) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => (Real.exp (-c * (b - t)) - Real.exp (-c * (t - a))) / c)
      (Real.exp (-c * (t - a)) + Real.exp (-c * (b - t))) t := by
    have h2 := (((hasDerivAt_id t).const_sub b).const_mul (-c)).exp
    have h3 := (((hasDerivAt_id t).sub_const a).const_mul (-c)).exp
    refine ((h2.sub h3).div_const c).congr_deriv ?_
    field_simp
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    ((by fun_prop : Continuous fun t => Real.exp (-c * (t - a)) +
      Real.exp (-c * (b - t))).intervalIntegrable _ _)]
  rw [sub_sub_cancel, add_sub_cancel_left]
  have h2 := Real.exp_pos (-c * (b - r - a))
  have h3 := Real.exp_pos (-c * (b - (a + r)))
  rw [← sub_div, div_mul_eq_mul_div]
  gcongr
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
include hN

/-- **A connection is near one critical class only.** -/
theorem exists_forall_isNear_eq : ∃ δ > 0, ∀ A (s s' : N.CriticalClass),
    N.IsNear δ A s → N.IsNear δ A s' → s = s' := by
  obtain ⟨δ, hδ, h⟩ := N.term.exists_isGaugeEquivalent_of_norm_le hN
  refine ⟨δ / 2, half_pos hδ, fun A s s' hs hs' => ?_⟩
  obtain ⟨X, rfl, g, hg, hX⟩ := hs
  obtain ⟨X', rfl, g', hg', hX'⟩ := hs'
  have hi := inv_mem_gaugeGroup hg
  refine Quotient.sound (h X.1 X'.1 X.2 X'.2 ⟨(fun y => (g y)⁻¹) * g', mul_mem hi hg', fun y => ?_⟩)
  have h1 : N.bundle.gaugeTransform (fun y => (g y)⁻¹) (N.bundle.gaugeTransform g A) = A := by
    rw [← gaugeTransform_mul hg hi, show (g * fun y => (g y)⁻¹) = 1 from
      funext fun y => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hg y), gaugeTransform_one]
  have h2 : ‖N.bundle.gaugeTransform (fun y => (g y)⁻¹) X.1 y - A y‖ ≤ δ / 2 := by
    conv_lhs => rw [← h1]
    refine (norm_gaugeTransform_sub_gaugeTransform (u := fun y => (g y)⁻¹) (hi.2 y) _ _).trans_le ?_
    exact (norm_sub_rev _ _).trans_le (hX y)
  rw [gaugeTransform_mul hi hg']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (N.bundle.gaugeTransform g' A y) _).trans
    ((add_le_add ?_ (hX' y)).trans_eq (add_halves δ))
  exact (norm_gaugeTransform_sub_gaugeTransform (hg'.2 y) _ _).trans_le h2

/-- **The slices of a connection with small gradient** are near one critical class. -/
theorem exists_forall_isNear : ∃ δ > 0, ∃ C > 0,
    ∀ (A : ℝ × N.Slice → FormSpace) (a b m : ℝ), N.bundle.cylinder.IsConnection A → a ≤ b →
      m ≤ δ → (∀ t ∈ Icc a b, ∀ y, ‖N.term.gradient (timeSlice A t) y‖ ≤ m) →
        ∃ s, ∀ t ∈ Icc a b, N.IsNear (C * m) (timeSlice A t) s := by
  obtain ⟨δ₁, hδ₁, C, hC, h1⟩ := N.term.exists_norm_sub_le_gradient hN
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_forall_isNear_eq hN
  refine ⟨min δ₁ (δ₂ / (2 * C)), by positivity, C, hC, fun A a b m hA hab hm h => ?_⟩
  have h3 (t : ℝ) (ht : t ∈ Icc a b) : ∃ s, N.IsNear (C * m) (timeSlice A t) s := by
    obtain ⟨X, hX, g, hg, h3⟩ := h1 _ (hA.isConnectionPath_timeSlice.isConnection t) m
      (hm.trans (min_le_left _ _)) (h t ht)
    exact ⟨⟦⟨X, hX⟩⟧, ⟨X, hX⟩, rfl, g, hg, h3⟩
  have hm2 : C * m ≤ δ₂ / 2 := by
    have := hm.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨s, hs⟩ := h3 a (left_mem_Icc.2 hab)
  refine ⟨s, fun t ht => ?_⟩
  refine isPreconnected_Icc.induction₂ (fun t t' => ∀ s, N.IsNear (C * m) (timeSlice A t) s ↔
    N.IsNear (C * m) (timeSlice A t') s) (fun t ht => ?_)
    (fun _ _ _ _ _ _ h h' s => (h s).trans (h' s)) (fun _ _ _ _ h s => (h s).symm)
    (left_mem_Icc.2 hab) ht s |>.1 hs
  filter_upwards [nhdsWithin_le_nhds (eventually_norm_timeSlice_sub_le hA t (half_pos hδ₂)),
    self_mem_nhdsWithin] with t' h4 ht' s
  obtain ⟨s₀, hs₀⟩ := h3 t ht
  obtain ⟨s₁, hs₁⟩ := h3 t' ht'
  have h5 : s₀ = s₁ := h2 (timeSlice A t') _ _ ((hs₀.of_norm_sub_le h4).mono (by linarith))
    (hs₁.mono (by linarith))
  subst h5
  have h6 {t s} (ht : N.IsNear (C * m) (timeSlice A t) s₀) :
      N.IsNear (C * m) (timeSlice A t) s ↔ s = s₀ :=
    ⟨fun h => h2 _ _ _ (h.mono (by linarith)) (ht.mono (by linarith)), fun h => h ▸ ht⟩
  rw [h6 hs₀, h6 hs₁]

/-- **The gradient of a solution with little energy** decays into the interval. -/
theorem exists_gradient_le : ∃ ε > 0, ∃ δ > 0, ∃ C > 0,
    ∀ (A : ℝ × N.Slice → FormSpace) (a b e : ℝ), N.term.IsSolutionOn (Ioo a b) A → 0 ≤ e → e ≤ ε →
      ∫ t in Ioo a b, N.bundle.sliceEnergy A t ≤ e ^ 2 → ∀ t ∈ Icc (a + 1) (b - 1), ∀ y,
        ‖N.term.gradient (timeSlice A t) y‖ ≤ C * e * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, h⟩ := N.term.exists_velocity_decay hN
  refine ⟨ε, hε, δ, hδ, C, hC, fun A a b e hA he heε hE t ht y => ?_⟩
  obtain ⟨B, hB, hBA⟩ := hA.exists_isFlowLine
  have h1 (t : ℝ) (y : N.Slice) :
      ‖N.term.gradient (B t) y‖ = ‖N.term.gradient (timeSlice A t) y‖ := by
    obtain ⟨g, hg, h1⟩ := hBA t
    rw [h1, N.term.norm_gradient_gaugeTransform
      (hA.isConnection.isConnectionPath_timeSlice.isConnection t) hg]
  rw [← h1]
  refine h B a b e hB he heε (le_trans (le_of_eq ?_) hE) t ht y
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [hA.sliceEnergy_eq ht, h1]

/-- **Solutions with very little energy** are near one critical class. -/
theorem exists_isNear_of_energy_le {η : ℝ} (hη : 0 < η) : ∃ ε > 0,
    ∀ (A : ℝ × N.Slice → FormSpace) (a b : ℝ), N.term.IsSolutionOn (Ioo a b) A →
      ∫ t in Ioo a b, N.bundle.sliceEnergy A t ≤ ε → a + 1 ≤ b - 1 →
        ∃ s, ∀ t ∈ Icc (a + 1) (b - 1), N.IsNear η (timeSlice A t) s := by
  obtain ⟨ε, hε, δ, hδ, C, hC, h⟩ := exists_gradient_le hN
  obtain ⟨δ₁, hδ₁, C₁, hC₁, h1⟩ := exists_forall_isNear hN
  set e := min ε (min (δ₁ / C) (η / (C₁ * C)))
  have he : 0 < e := by positivity
  refine ⟨e ^ 2, by positivity, fun A a b hA hE hab => ?_⟩
  have h2 : C * e ≤ δ₁ := by
    have h2 : e ≤ δ₁ / C := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' hC] at h2
  have h3 : C₁ * (C * e) ≤ η := by
    have h3 : e ≤ η / (C₁ * C) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' (mul_pos hC₁ hC), mul_assoc] at h3
  obtain ⟨s, hs⟩ := h1 A (a + 1) (b - 1) (C * e) hA.isConnection hab h2 fun t ht y => by
    refine (h A a b e hA he.le (min_le_left _ _) hE t ht y).trans (mul_le_of_le_one_right
      (by positivity) (Real.exp_le_one_iff.2 ?_))
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg hδ.le (le_min (by linarith [ht.1]) (by linarith [ht.2]))
  exact ⟨s, fun t ht => (hs t ht).mono h3⟩

/-- **The energy of a solution with little energy** is near both ends of the interval, and the
solution is near one critical class in between. -/
theorem exists_energy_le : ∃ ε > 0, ∀ η > 0, ∃ r, 1 ≤ r ∧
    ∀ (A : ℝ × N.Slice → FormSpace) (a b : ℝ), N.term.IsSolutionOn (Ioo a b) A →
      ∫ t in Ioo a b, N.bundle.sliceEnergy A t ≤ ε → a + r ≤ b - r →
        ∫ t in Ioo (a + r) (b - r), N.bundle.sliceEnergy A t ≤ η := by
  obtain ⟨ε, hε, δ, hδ, C, hC, h⟩ := exists_gradient_le hN
  set K := N.frame.volume.real univ * (C * ε) ^ 2 * (2 / (2 * δ))
  have hK : 0 ≤ K := by positivity
  refine ⟨ε ^ 2, by positivity, fun η hη => ?_⟩
  have h1 : Tendsto (fun r => K * Real.exp (-(2 * δ) * r)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => -(2 * δ) * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul K
  obtain ⟨r, hr, hr1⟩ := ((h1.eventually_le_const hη).and (eventually_ge_atTop 1)).exists
  refine ⟨r, hr1, fun A a b hA hE hab => le_trans ?_ hr⟩
  have h2 (t : ℝ) (ht : t ∈ Ioo (a + r) (b - r)) : N.bundle.sliceEnergy A t ≤
      N.frame.volume.real univ * (C * ε) ^ 2 *
        (Real.exp (-(2 * δ) * (t - a)) + Real.exp (-(2 * δ) * (b - t))) := by
    rw [hA.sliceEnergy_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_assoc, mul_comm]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun y => ?_)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
    refine (pow_le_pow_left₀ (norm_nonneg _) (h A a b ε hA hε.le le_rfl hE t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ y) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Real.exp_nat_mul]
    rcases min_choice (t - a) (b - t) with h3 | h3 <;> rw [h3]
    · refine le_add_of_le_of_nonneg (le_of_eq ?_) (Real.exp_pos _).le
      congr 1
      push_cast
      ring
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (le_of_eq ?_)
      congr 1
      push_cast
      ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hab
    (hA.isConnection.continuous_sliceEnergy.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h2
  rw [intervalIntegral.integral_const_mul] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left (integral_exp_le (by positivity))
    (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- **Segments with little energy** have no energy in the limit. -/
theorem exists_isCalmBetween : ∃ ε > 0, ∀ {ι : Type*} {l : Filter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} [l.NeBot],
    N.IsSegment l A a b s s' → (∀ᶠ n in l, ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t ≤ ε) →
      s = s' ∧ N.IsCalmBetween l A a b s := by
  obtain ⟨ε, hε, h⟩ := exists_energy_le hN
  obtain ⟨δ₀, hδ₀, hu⟩ := exists_forall_isNear_eq hN
  refine ⟨ε / 2, half_pos hε, fun {ι l A a b s s' _} hA hE => ?_⟩
  have hi (n : ι) (s t : ℝ) : IntervalIntegrable (N.bundle.sliceEnergy (A n)) volume s t :=
    (hA.isConnection n).continuous_sliceEnergy.intervalIntegrable _ _
  have h0 (n : ι) (t : ℝ) : 0 ≤ N.bundle.sliceEnergy (A n) t :=
    QuaternionBundle.sliceEnergy_nonneg _ _
  have h1 {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun n =>
      ∫ t in (a n - r)..(b n + r), N.bundle.sliceEnergy (A n) t) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun η hη => hA.le.mono fun n hn => hη.trans_le
      (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 n t), fun η hη => ?_⟩
    obtain ⟨r₀, hr₀, h⟩ := h (η / 2) (half_pos hη)
    have hR : 0 ≤ r + r₀ := by linarith
    have hε4 : 0 < ε / 4 := by positivity
    filter_upwards [hA.isSolutionOn (r + r₀), hA.le, hE,
      (hA.left.tendsto_energy hR).eventually_le_const hε4,
      (hA.right.tendsto_energy hR).eventually_le_const hε4] with n h2 h3 h4 h5 h6
    have h7 := h (A n) (a n - (r + r₀)) (b n + (r + r₀)) h2 (by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      have h7 := intervalIntegral.integral_add_adjacent_intervals (hi n (a n - (r + r₀)) (a n))
        (hi n (a n) (b n))
      have h7' := intervalIntegral.integral_add_adjacent_intervals (hi n (a n - (r + r₀)) (b n))
        (hi n (b n) (b n + (r + r₀)))
      have h8 := intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (ae_of_all _ (h0 n)) (hi n (a n - (r + r₀)) (a n + (r + r₀))) (b := a n)
      have h9 := intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (ae_of_all _ (h0 n)) (hi n (b n - (r + r₀)) (b n + (r + r₀))) (a := b n)
      linarith) (by linarith)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at h7
    convert h7.trans_lt (half_lt_self hη) using 2 <;> ring
  have h2 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l,
      (∀ t ∈ Icc (a n) (b n), N.IsNear δ (timeSlice (A n) t) s) ∧ s = s' := by
    have hδ' : 0 < min δ δ₀ := lt_min hδ hδ₀
    obtain ⟨ε', hε', h⟩ := exists_isNear_of_energy_le hN hδ'
    filter_upwards [hA.isSolutionOn 1, hA.le, (h1 zero_le_one).eventually_le_const hε',
      hA.left.isNear hδ₀, hA.right.isNear hδ₀] with n h2 h3 h4 h5 h6
    obtain ⟨s₀, hs₀⟩ := h (A n) (a n - 1) (b n + 1) h2 (by
      rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)])
      (by linarith)
    rw [sub_add_cancel, add_sub_cancel_right] at hs₀
    obtain rfl : s₀ = s := hu _ _ _ ((hs₀ _ (left_mem_Icc.2 h3)).mono (min_le_right _ _)) h5
    obtain rfl : s₀ = s' := hu _ _ _ ((hs₀ _ (right_mem_Icc.2 h3)).mono (min_le_right _ _)) h6
    exact ⟨fun t ht => (hs₀ t ht).mono (min_le_left _ _), rfl⟩
  obtain rfl : s = s' := (h2 one_pos).exists.choose_spec.2
  exact ⟨rfl, hA, h1, fun hδ => (h2 hδ).mono fun n hn => hn.1⟩

end FurtherProofs.Orbifold.SliceDatum
