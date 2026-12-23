/-
Gradient lines with little energy in each window of time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Decay

/-!
# Gradient lines with little energy in each window

A long gradient line of the perturbed Chern-Simons function which has little energy in each window
of length one has little energy altogether, if all critical connections are irreducible and
non-degenerate: the velocity decays off the ends of each part with little energy, so most of the
energy of this part lies in a bounded number of windows.  So the velocity decays off the ends of the
whole line.

## Main results

* `FurtherProofs.InstantonKnot.exists_integral_le_of_windows`: functions which decay off the ends
  of each interval on which they have a small integral.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_velocity_le_of_windows`: gradient lines.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Windows

variable {g : ℝ → ℝ} {a b δ η : ℝ}

/-- A function with a small integral over each window of length one has a bounded integral over
bounded intervals. -/
theorem integral_le_of_windows (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) (hab : a + 1 ≤ b)
    (hw : ∀ t, a ≤ t → t + 1 ≤ b → ∫ s in t..t + 1, g s ≤ η) (m : ℕ) {c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) (hm : d ≤ c + m) : ∫ s in c..d, g s ≤ m * η := by
  have hη : 0 ≤ η := (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t).trans
    (hw a le_rfl hab)
  induction m generalizing c with
  | zero =>
    obtain rfl : c = d := hcd.antisymm (by simpa using hm)
    simp
  | succ m ih =>
    rw [Nat.cast_succ, add_one_mul]
    rcases le_total d (c + 1) with h | h
    · refine (intervalIntegral.integral_mono_interval (min_le_left c (b - 1)) hcd ?_
        (ae_of_all _ h0) (hg.intervalIntegrable _ _)).trans
          ((hw _ (le_min hac (by linarith)) ?_).trans (le_add_of_nonneg_left (by positivity)))
      · rw [← min_add_add_right]
        exact le_min h (by linarith)
      · linarith [min_le_right c (b - 1)]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable c (c + 1))
        (hg.intervalIntegrable (c + 1) d), add_comm]
      refine add_le_add (ih (by linarith) h ?_) (hw c hac (h.trans hdb))
      push_cast at hm
      linarith

/-- The integral of an exponential function of the distance to the ends, off the ends. -/
theorem integral_exp_min_le (hδ : 0 < δ) {r : ℝ} (hr : a + r ≤ b - r) :
    ∫ s in (a + r)..(b - r), Real.exp (-δ * min (s - a) (b - s)) ≤
      2 * Real.exp (-δ * r) / δ := by
  have h1 (s : ℝ) : Real.exp (-δ * min (s - a) (b - s)) ≤
      Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)) := by
    rcases min_choice (s - a) (b - s) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 (s : ℝ) : HasDerivAt (fun s => -Real.exp (-δ * (s - a)) / δ + Real.exp (-δ * (b - s)) / δ)
      (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s))) s := by
    have h3 := ((((hasDerivAt_id s).sub_const a).const_mul (-δ)).exp.neg.div_const δ).add
      ((((hasDerivAt_id s).const_sub b).const_mul (-δ)).exp.div_const δ)
    refine h3.congr_deriv ?_
    simp only [id]
    field_simp
  have hc : Continuous fun s => Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)) := by fun_prop
  refine (intervalIntegral.integral_mono_on hr ((by fun_prop : Continuous fun s =>
    Real.exp (-δ * min (s - a) (b - s))).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun s _ => h1 s).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s) (hc.intervalIntegrable _ _)]
  have h4 : 0 ≤ Real.exp (-δ * (b - r - a)) / δ := by positivity
  have h5 : 0 ≤ Real.exp (-δ * (b - (a + r))) / δ := by positivity
  have h6 : a + r - a = r := by ring
  have h7 : b - (b - r) = r := by ring
  rw [h6, h7, neg_div, neg_div, two_mul, add_div]
  linarith

/-- **Functions which decay off the ends** of each interval on which they have a small integral have
a small integral, if the integrals over the windows of length one are small enough. -/
theorem exists_integral_le_of_windows {K e : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (he : 0 < e) :
    ∃ η > 0, ∀ (g : ℝ → ℝ) (a b : ℝ), Continuous g → (∀ t, 0 ≤ g t) → a + 1 ≤ b →
      (∀ t, a ≤ t → t + 1 ≤ b → ∫ s in t..t + 1, g s ≤ η) →
      (∀ d ∈ Icc a b, ∫ s in a..d, g s ≤ e → ∀ t ∈ Icc (a + 1) (d - 1),
        g t ≤ K * e * Real.exp (-δ * min (t - a) (d - t))) → ∫ s in a..b, g s ≤ e := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ K * (2 * Real.exp (-δ * m) / δ) ≤ 1 / 2 := by
    have h1 : Filter.Tendsto (fun m : ℕ => K * (2 * Real.exp (-δ * m) / δ)) Filter.atTop
        (nhds (K * (2 * 0 / δ))) := by
      refine ((((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).congr fun m => ?_).const_mul 2).div_const
          δ).const_mul K
      simp
    have h2 : K * (2 * 0 / δ) < 1 / 2 := by simp
    exact ((Filter.eventually_ge_atTop 1).and ((h1.eventually_lt_const h2).mono
      fun _ => le_of_lt)).exists
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
  refine ⟨e / (8 * m), by positivity, fun g a b hg h0 hab hw h => le_of_not_gt fun hlt => ?_⟩
  have hi := hg.intervalIntegrable (μ := volume)
  obtain ⟨d, hd, hde⟩ := intermediate_value_Icc (by linarith : a ≤ b)
    (intervalIntegral.continuous_primitive hi a).continuousOn
      ⟨by simpa using he.le, hlt.le⟩
  have hde : ∫ s in a..d, g s = e := hde
  have hend {c c' : ℝ} (h1 : a ≤ c) (h2 : c ≤ c') (h3 : c' ≤ b) (h4 : c' ≤ c + m) :
      ∫ s in c..c', g s ≤ e / 8 := by
    refine (integral_le_of_windows hg h0 hab hw m h1 h2 h3 h4).trans_eq ?_
    field_simp
  rcases le_total (a + m) (d - m) with h1 | h1
  · have h2 := hend le_rfl (by linarith : a ≤ a + m) (by linarith [hd.2]) le_rfl
    have h3 := hend (by linarith) (by linarith : d - m ≤ d) hd.2 (by linarith)
    have h4 : ∫ s in (a + m)..(d - m), g s ≤ e / 2 := by
      have h5 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      refine (intervalIntegral.integral_mono_on h1 (hi _ _) ((by fun_prop : Continuous fun s =>
        K * e * Real.exp (-δ * min (s - a) (d - s))).intervalIntegrable _ _) fun s hs =>
          h d hd hde.le s ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans ?_
      rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (integral_exp_min_le hδ h1) (by positivity)).trans ?_
      calc K * e * (2 * Real.exp (-δ * m) / δ) = K * (2 * Real.exp (-δ * m) / δ) * e := by ring
        _ ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right hm.2 he.le
        _ = e / 2 := by ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (a + m)) (hi (a + m) d),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (a + m) (d - m)) (hi (d - m) d)] at hde
    linarith
  · have h5 : max a (d - m) ≤ d := max_le hd.1 (sub_le_self d hm0.le)
    have h2 := hend le_rfl (le_max_left a (d - m)) (h5.trans hd.2)
      (by rcases max_choice a (d - m) with h | h <;> rw [h] <;> linarith)
    have h3 := hend (le_max_left a (d - m)) h5 hd.2
      (by linarith [le_max_right a (d - m)])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (max a (d - m))) (hi _ d)] at hde
    linarith

end Windows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F)

/-- **Gradient lines with little energy in each window of length one are slow.** -/
theorem exists_velocity_le_of_windows [ConnectedSpace N] (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0,
    ∃ C > 0, ∀ A a b, S.IsFlowLine (Ioo a b) A → (∀ t, a ≤ t → t + 1 ≤ b →
      ∫ s in t..(t + 1), ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤ ε) →
        ∀ t ∈ Icc (a + 1) (b - 1), ∀ x,
          ‖S.gradient (A t) x‖ ≤ C * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, h⟩ := S.exists_velocity_decay hS
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  obtain ⟨η, hη, hw⟩ := exists_integral_le_of_windows (δ := 2 * δ) (K := C ^ 2 * T.volume.real univ)
    (by positivity) (by positivity) (pow_pos he 2)
  refine ⟨η, hη, δ, hδ, C, hC, fun A a b hA hAw t ht x => ?_⟩
  have hab : a + 1 ≤ b := by linarith [ht.1, ht.2]
  let g (s : ℝ) : ℝ := ∫ x, ‖pathVelocity A s x‖ ^ 2 ∂T.volume
  have hv : Continuous fun p : ℝ × N => ‖pathVelocity A p.1 p.2‖ ^ 2 :=
    hA.isConnectionPath.velocity.isSmooth.continuous_norm.pow 2
  have hg : Continuous g := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun s x => ‖pathVelocity A s x‖ ^ 2) hv isCompact_univ
  have hgA {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      ∫ s in Ioo c d, ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume = ∫ s in c..d, g s := by
    rw [(hA.mono (Ioo_subset_Ioo hac hdb)).integral_gradient_eq measurableSet_Ioo,
      intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  have hen : ∫ s in a..b, g s ≤ e ^ 2 := by
    refine hw g a b hg (fun s => integral_nonneg fun x => sq_nonneg _) hab (fun s h1 h2 => ?_)
      fun d hd hde s hs => ?_
    · rw [← hgA h1 (by linarith) h2, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
      exact hAw s h1 h2
    · have h1 := h A a d e (hA.mono (Ioo_subset_Ioo_right hd.2)) he.le (min_le_left _ _)
        ((hgA le_rfl hd.1 hd.2).trans_le hde) s hs
      have h2 : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2, hd.2]⟩
      refine (integral_mono ((hv.comp (Continuous.prodMk_right s)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const ((C * e * Real.exp (-δ * min (s - a) (d - s))) ^ 2))
          fun x => ?_).trans_eq ?_
      · refine (congrArg (‖·‖ ^ 2) (hA.velocity_eq h2 x)).trans_le ?_
        rw [norm_neg]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
      · rw [integral_const, smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
  refine (h A a b e hA he.le (min_le_left _ _)
    ((hgA le_rfl (by linarith) le_rfl).trans_le hen) t ht x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (min_le_right _ _))
    (Real.exp_pos _).le

end SliceTerm

end FurtherProofs.InstantonKnot
