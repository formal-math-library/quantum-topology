/-
The energy of curves whose actions at the punctures converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy

/-!
# The energy of curves with punctures

If the actions of a curve have limits at its punctures and at infinity, then its energy is the
difference of these limits.

## Main result

* `KnotContact.Compactness.IsFamily.energy_eq_of_tendsto`
-/

open Filter MeasureTheory Metric Set Topology

noncomputable section

namespace KnotContact.Compactness

/-- **The energy of a curve** off finitely many points of the real line is its action at infinity
less its actions at these points. -/
theorem IsFamily.energy_eq_of_tendsto {𝒯 : Set Target} {L : Set Phase} {T : Target}
    {w : ℂ → Phase} (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯) {κ : Type*} [Fintype κ]
    {b : κ → ℝ} (hb : Function.Injective b)
    (hw : IsCurve T.acs L upperHalf {z | ∀ i, z ≠ b i} w) {A : κ → ℝ} {A₀ : ℝ}
    (hA₀ : Tendsto (T.halfAction w 0) atTop (𝓝 A₀))
    (hA : ∀ i, Tendsto (T.halfAction w (b i)) (𝓝[>] 0) (𝓝 (A i))) :
    ∑ i, A i ≤ A₀ ∧
      T.energy upperHalf {z | ∀ i, z ≠ b i} w = ENNReal.ofReal (A₀ - ∑ i, A i) := by
  have hs0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs0, .of_forall fun m => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  have hr : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  set D : ℕ → Set ℂ := fun m => ball (0 : ℂ) m \ ⋃ i, closedBall (b i : ℂ) (1 / ((m : ℝ) + 1))
  have h1 : ∀ᶠ m : ℕ in atTop,
      ∑ i, T.halfAction w (b i) (1 / ((m : ℝ) + 1)) ≤ T.halfAction w 0 m ∧
        T.energy upperHalf (D m) w = ENNReal.ofReal
          (T.halfAction w 0 m - ∑ i, T.halfAction w (b i) (1 / ((m : ℝ) + 1))) := by
    have h2 : ∀ᶠ m : ℕ in atTop, ∀ i j, i ≠ j →
        1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) < |b i - b j| :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        · refine ((hs0.add hs0).eventually_lt_const ?_).mono fun m hm _ => hm
          rw [add_zero]
          exact abs_pos.2 (sub_ne_zero.2 fun h => hij (hb h))
    filter_upwards [h2, eventually_all.2 fun i => hr.eventually_gt_atTop (|b i| + 1),
      hr.eventually_gt_atTop 0] with m h2 h3 h4
    have h5 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h6 := h.energy_eq hL hT hw (x := 0) h4 (p := b) (s := fun _ => 1 / ((m : ℝ) + 1))
      (fun _ => Nat.one_div_pos_of_nat) (fun i => by rw [sub_zero]; linarith [h3 i]) h2
      fun z hz i hi => hz.1.2 (mem_iUnion.2 ⟨i, hi ▸ mem_ball_self Nat.one_div_pos_of_nat⟩)
    simpa only [Complex.ofReal_zero] using h6
  have h2 := (hA₀.comp hr).sub (tendsto_finsetSum Finset.univ fun i _ => (hA i).comp hs)
  refine ⟨sub_nonneg.1 (ge_of_tendsto h2 (h1.mono fun m hm => sub_nonneg.2 hm.1)), ?_⟩
  have hDm : Monotone D := fun m k hmk => sdiff_subset_sdiff (ball_subset_ball (Nat.cast_le.2 hmk))
    (iUnion_mono fun i => closedBall_subset_closedBall (Nat.one_div_le_one_div hmk))
  have hDU : ⋃ m, D m = {z : ℂ | ∀ i, z ≠ b i} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨m, -, hz⟩ i rfl
      exact hz (mem_iUnion.2 ⟨i, mem_closedBall_self (by positivity)⟩)
    · intro hz
      obtain ⟨m, hm, hm'⟩ := ((eventually_all.2 fun i => hs0.eventually_lt_const
        (norm_pos_iff.2 (sub_ne_zero.2 (hz i)))).and (hr.eventually_gt_atTop ‖z‖)).exists
      refine ⟨m, mem_ball_zero_iff.2 hm', fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (hm i).not_ge (mem_closedBall_iff_norm.1 hi)
  have h3 := tendsto_measure_iUnion_atTop (μ := T.energyMeasure upperHalf w) hDm
  rw [hDU, T.energyMeasure_apply w hw.isOpen.measurableSet] at h3
  refine tendsto_nhds_unique h3 (((ENNReal.continuous_ofReal.tendsto _).comp h2).congr' ?_)
  filter_upwards [h1] with m hm
  exact hm.2.symm.trans (T.energyMeasure_apply w (isOpen_ball.measurableSet.diff
    (MeasurableSet.iUnion fun i => isClosed_closedBall.measurableSet))).symm

end KnotContact.Compactness

end
