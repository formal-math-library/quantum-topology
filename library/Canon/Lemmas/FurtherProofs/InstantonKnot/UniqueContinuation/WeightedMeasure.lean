/-
Measures on an interval which satisfy weighted estimates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# Measures with weighted estimates

The solutions of an equation on a product with an interval are measured by the norms of their
restrictions to the slices.  If the equation gives an estimate for all weights
`exp (l / 2 * (s - b) ^ 2)`, near `b`, then a solution which vanishes on some slices vanishes on
all.

## Main result

* `FurtherProofs.InstantonKnot.measure_eq_zero_of_weight_le`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (neckWeight contDiff_neckWeight)

namespace FurtherProofs.InstantonKnot

variable {m : Measure ℝ} {J : Set ℝ}

/-- If the weights are larger on a set than where a cut-off varies, the set is null. -/
private theorem measure_eq_zero_of_cutoff {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hm : m (tsupport θ) < ⊤) {c A b r : ℝ} (hr : 0 ≤ r)
    (h : ∀ l ≥ c, (l - c) * ∫ s, (neckWeight l b s * θ s) ^ 2 ∂m ≤
      A * ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂m) {L : Set ℝ} (hL : MeasurableSet L)
    (h1 : ∀ s ∈ L, θ s = 1 ∧ r ≤ |s - b|) (h2 : ∀ᵐ s ∂m, deriv θ s ≠ 0 → |s - b| ≤ r) :
    m L = 0 := by
  have hLθ : L ⊆ tsupport θ := fun s hs => subset_tsupport θ (by simp [(h1 s hs).1])
  set μ := m.restrict (tsupport θ)
  have : IsFiniteMeasure μ := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := hc.deriv.exists_bound_of_continuous hθ'
  have hw (l s : ℝ) : neckWeight l b s ^ 2 = Real.exp (l * |s - b| ^ 2) := by
    rw [neckWeight, ← Real.exp_nat_mul, sq_abs]
    congr 1
    push_cast
    ring
  have key (l : ℝ) (hl : 0 ≤ l) (hlc : c ≤ l) :
      (l - c) * μ.real L ≤ |A| * (D ^ 2 * μ.real univ) := by
    have f1 : ∫ s, (neckWeight l b s * θ s) ^ 2 ∂μ = ∫ s, (neckWeight l b s * θ s) ^ 2 ∂m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        simp [image_eq_zero_of_notMem_tsupport hs]
    have f2 : ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂μ =
        ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        simp [image_eq_zero_of_notMem_tsupport fun h' => hs (tsupport_deriv_subset h')]
    have e1 := h l hlc
    rw [← f1, ← f2] at e1
    have i1 : Integrable (fun s => (neckWeight l b s * θ s) ^ 2) μ :=
      (((contDiff_neckWeight l b).continuous.mul hθ.continuous).pow
        2).integrable_of_hasCompactSupport (.intro hc fun s hs => by
          simp [image_eq_zero_of_notMem_tsupport hs])
    have e2 : μ.real L * Real.exp (l * r ^ 2) ≤ ∫ s, (neckWeight l b s * θ s) ^ 2 ∂μ := by
      rw [← smul_eq_mul, ← integral_indicator_const _ hL]
      refine integral_mono ((integrable_const _).indicator hL) i1 fun s => ?_
      by_cases hs : s ∈ L
      · rw [indicator_of_mem hs, (h1 s hs).1, mul_one, hw]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (h1 s hs).2 2) hl)
      · rw [indicator_of_notMem hs]
        positivity
    have e3 : ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂μ ≤
        μ.real univ * (Real.exp (l * r ^ 2) * D ^ 2) := by
      rw [← smul_eq_mul, ← integral_const]
      refine integral_mono_of_nonneg (ae_of_all _ fun s => by positivity) (integrable_const _) ?_
      filter_upwards [ae_restrict_of_ae h2] with s hs
      rw [mul_pow, hw]
      by_cases h0 : deriv θ s = 0
      · rw [h0, zero_pow two_ne_zero, mul_zero]
        positivity
      · rw [← sq_abs (deriv θ s)]
        exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hs h0) 2) hl))
          (pow_le_pow_left₀ (abs_nonneg _) (hD s) 2) (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hlc)
    have e5 := mul_le_mul_of_nonneg_left e3 (abs_nonneg A)
    have e6 := mul_le_mul_of_nonneg_right (le_abs_self A)
      (integral_nonneg fun s => by positivity : 0 ≤ ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂μ)
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (l * r ^ 2))
    linarith
  have h3 : μ.real L = 0 := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) measureReal_nonneg
    obtain ⟨k, hk⟩ := exists_nat_gt (|A| * (D ^ 2 * μ.real univ) / μ.real L)
    have h4 := key (|c| + k) (by positivity) ((le_abs_self c).trans (by simp))
    rw [div_lt_iff₀ h3] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self c)) h3.le]
  rwa [measureReal_eq_zero_iff, Measure.restrict_eq_self _ hLθ] at h3

/-- **A measure on an interval which satisfies weighted estimates** near each point is zero if it
vanishes on an open set that meets the interval. -/
theorem measure_eq_zero_of_weight_le (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hm : ∀ K ⊆ J, IsCompact K → m K < ⊤)
    (h : ∀ K ⊆ J, IsCompact K → ∃ η > 0, ∃ c A : ℝ, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → tsupport θ ⊆ K →
      ∀ l ≥ c, ∀ b : ℝ, (∀ s ∈ tsupport θ, |s - b| ≤ η) →
        (l - c) * ∫ s, (neckWeight l b s * θ s) ^ 2 ∂m ≤
          A * ∫ s, (neckWeight l b s * deriv θ s) ^ 2 ∂m) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : m (J ∩ O) = 0) : m J = 0 := by
  set Z : Set ℝ := {s | ∃ U ∈ 𝓝 s, m U = 0}
  have hZ : IsOpen Z := isOpen_iff_mem_nhds.2 fun s ⟨U, hU, hU0⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, hU0⟩
  suffices hJZ : J ⊆ Z from measure_null_of_locally_null _ fun s hs => by
    obtain ⟨U, hU, hU0⟩ := hJZ hs
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hU0⟩
  obtain ⟨z, hz⟩ := hne
  refine hJc.isPreconnected.subset_of_closure_inter_subset hZ
    ⟨z, hz.1, J ∩ O, (hJ.inter hO).mem_nhds hz, h0⟩ ?_
  rintro s ⟨hsZ, hs⟩
  obtain ⟨δ, hδ, hδJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds hs)
  rw [Real.closedBall_eq_Icc] at hδJ
  obtain ⟨η, hη, c, A, hcA⟩ := h _ hδJ isCompact_Icc
  have key {a₀ a b b₀ : ℝ} (ha : a₀ < a) (hb : b < b₀) (ha₀ : s - δ ≤ a₀) (hb₀ : b₀ ≤ s + δ)
      {q r : ℝ} (hr : 0 ≤ r) (hq : ∀ s ∈ Icc a₀ b₀, |s - q| ≤ η) (h1 : ∀ s ∈ Icc a b, r ≤ |s - q|)
      (h2 : ∀ᵐ s ∂m, s ∈ Ioo a₀ a ∪ Ioo b b₀ → |s - q| ≤ r) : m (Icc a b) = 0 := by
    obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ)
      (n := (⊤ : ℕ∞)) (isClosed_Icc (a := a) (b := b))
      (t := Icc ((a₀ + a) / 2) ((b + b₀) / 2)) (by
        rw [interior_Icc]
        exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hθt : tsupport θ ⊆ Ioo a₀ b₀ := (closure_minimal (Function.support_subset_iff'.2 hθ0)
      isClosed_Icc).trans fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc : HasCompactSupport θ := .intro isCompact_Icc hθ0
    have hθJ : tsupport θ ⊆ Icc (s - δ) (s + δ) :=
      (hθt.trans Ioo_subset_Icc_self).trans (Icc_subset_Icc ha₀ hb₀)
    have hθ : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1 θ.contMDiff
    have h3 {s : ℝ} (hs : s ∈ Icc a b) : θ =ᶠ[𝓝 s] fun _ => 1 :=
      hθ1.filter_mono (nhds_le_nhdsSet hs)
    refine measure_eq_zero_of_cutoff hθ hc (hm _ (hθJ.trans hδJ) hc) hr
      (fun l hl => hcA θ hθ hθJ l hl q fun s hs => hq s (Ioo_subset_Icc_self (hθt hs)))
      measurableSet_Icc (fun s hs => ⟨(h3 hs).self_of_nhds, h1 s hs⟩) ?_
    filter_upwards [h2] with s hs hs0
    have h4 := hθt (by_contra fun h' => hs0 (image_eq_zero_of_notMem_tsupport fun h'' =>
      h' (tsupport_deriv_subset h'')))
    have h5 : s ∉ Icc a b := fun h' => hs0 (by rw [(h3 h').deriv_eq, deriv_const])
    refine hs ?_
    obtain h6 | h6 := lt_or_ge s a
    · exact Or.inl ⟨h4.1, h6⟩
    · exact Or.inr ⟨not_le.1 fun h7 => h5 ⟨h6, h7⟩, h4.2⟩
  -- a point near `s` about which the measure vanishes
  set ρ := min δ η / 4
  have hρ : 0 < ρ := by positivity
  have hρδ : 4 * ρ ≤ δ := by linarith [min_le_left δ η, show 4 * ρ = min δ η by ring]
  have hρη : 4 * ρ ≤ η := by linarith [min_le_right δ η, show 4 * ρ = min δ η by ring]
  obtain ⟨z, ⟨U, hU, hU0⟩, hzs⟩ := Metric.mem_closure_iff.1 hsZ ρ hρ
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set ε' := min ε ρ
  have hε' : 0 < ε' := by positivity
  have hn := measure_eq_zero_iff_ae_notMem.1 hU0
  have hz' (y : ℝ) (hy : |y - z| < ε') : y ∈ U :=
    hεU (by rw [Metric.mem_ball, Real.dist_eq]; exact hy.trans_le (min_le_left _ _))
  have hερ : ε' ≤ ρ := min_le_right _ _
  rw [Real.dist_eq, abs_lt] at hzs
  obtain hzs' | hzs' := le_total z s
  · refine ⟨Icc (z - ε' / 4) (s + ρ / 4), Icc_mem_nhds (by linarith) (by linarith),
      key (a₀ := z - ε' / 2) (b₀ := s + ρ / 2) (q := s + ρ / 2) (r := ρ / 4) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (fun y hy => ?_)
        (fun y hy => ?_) ?_⟩
    · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · rw [le_abs]; right; linarith [hy.2]
    · filter_upwards [hn] with y hy hy'
      obtain hy' | hy' := hy'
      · exact absurd (hz' y (by rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2])) hy
      · rw [abs_le]; constructor <;> linarith [hy'.1, hy'.2]
  · refine ⟨Icc (s - ρ / 4) (z + ε' / 4), Icc_mem_nhds (by linarith) (by linarith),
      key (a₀ := s - ρ / 2) (b₀ := z + ε' / 2) (q := s - ρ / 2) (r := ρ / 4) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (fun y hy => ?_)
        (fun y hy => ?_) ?_⟩
    · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · rw [le_abs]; left; linarith [hy.1]
    · filter_upwards [hn] with y hy hy'
      obtain hy' | hy' := hy'
      · rw [abs_le]; constructor <;> linarith [hy'.1, hy'.2]
      · exact absurd (hz' y (by rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2])) hy

end FurtherProofs.InstantonKnot
