/-
Functions on a punctured surface that tend to zero at the punctures.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# Functions that vanish at the punctures

A smooth function on a punctured surface that tends to zero at the punctures is a uniform limit of
smooth functions that vanish near them.  If its image under the operator `f ↦ df(X) + i df(iX)` also
tends to zero, then the images converge uniformly, too.

## Main definition

* `FarFloer.Taubes.IsVanishing g`: the function `g` is smooth off the punctures and tends to zero
  there.

## Main results

* `FarFloer.Taubes.IsVanishing.mem_values`, `FarFloer.Taubes.IsVanishing.mem_fields`: limits of test
  functions.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f g : v.Domain → ℂ} {p z : v.Domain}

/-- Convergence of bounded functions is uniform convergence. -/
theorem BoundedMap.tendsto_iff {Y V ι : Type*} [NormedAddCommGroup V] {F : ι → BoundedMap Y V}
    {G : BoundedMap Y V} {L : Filter ι} :
    Tendsto F L (𝓝 G) ↔ TendstoUniformly (fun i y => F i y) (fun y => G y) L := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  refine ⟨fun h ε hε => (h ε hε).mono fun i hi y => ?_, fun h ε hε =>
    (h (ε / 2) (half_pos hε)).mono fun i hi => ?_⟩
  · rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hi
    exact ((F i - G).norm_apply_le y).trans_lt hi
  · rw [dist_eq_norm]
    refine ((BoundedMap.norm_le (half_pos hε).le).2 fun y => ?_).trans_lt (half_lt_self hε)
    have h1 := hi y
    rw [dist_comm, dist_eq_norm] at h1
    exact h1.le

/-- **Cut-offs** on a punctured surface. -/
theorem exists_cutoffs [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) : ∃ (χ : ℕ → v.Domain → ℝ) (C : ℝ),
      (∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ n) v.interior) ∧
      (∀ n, ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, χ n z = 0) ∧ (∀ n z, χ n z ∈ Icc 0 1) ∧
      (∀ n, ∀ z ∈ v.interior, ‖surfaceOperator v X 0 (fun z => (χ n z : ℂ)) z‖ ≤ C) ∧
      ∀ K ⊆ v.interior, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, χ n =ᶠ[𝓝 z] 1 := by
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hNc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (N z : ℂ)) v.interior :=
    ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hN.contMDiffOn
  obtain ⟨C, hC⟩ := exists_norm_le_of_punctures (contMDiffOn_surfaceOperator (T := 0)
    (fun _ => exists_isCoordinate hX) contMDiffOn_const hNc).continuousOn fun p hp =>
      ⟨1, (hN.eventually_surfaceOperator hX hp).mono fun z hz => by
        rw [hz, norm_mul, norm_conj, norm_endTurn, mul_one]
        rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]⟩
  have htop (p) (hp : p ∈ v.punctures) : Tendsto N (𝓝[≠] p) atTop :=
    (tendsto_re_endCoordinate p (σ p)).congr' ((hN.eventually_eq p hp).mono fun z hz => hz.symm)
  set φ : ℕ → ℝ → ℝ := fun n x => Real.smoothTransition (n + 1 - x)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  refine ⟨fun n z => φ n (N z), 2 * C, fun n => (hφ n).contMDiff.comp_contMDiffOn hN.contMDiffOn,
    fun n p hp => ?_, fun n z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun n z hz => ?_, fun K hK hKc => ?_⟩
  · filter_upwards [(htop p hp).eventually_ge_atTop (n + 1)] with z hz
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz)
  · have h1 : HasDerivAt (φ n) (-deriv Real.smoothTransition (n + 1 - N z)) (N z) := by
      have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (n + 1 - N z)).hasDerivAt
      exact (h2.comp (N z) ((hasDerivAt_id (N z)).const_sub (n + 1 : ℝ))).congr_deriv (by simp)
    rw [surfaceOperator_comp hz (mdifferentiableAt_of_contMDiffOn hN.contMDiffOn hz) h1, norm_mul,
      ofReal_neg, norm_neg, norm_real, Real.norm_of_nonneg
        (Real.smoothTransition.monotone.deriv_nonneg)]
    exact mul_le_mul (Real.deriv_smoothTransition_le_two _) (hC z) (norm_nonneg _) zero_le_two
  · obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hN.contMDiffOn.continuousOn.mono hK)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop B] with n hn z hz
    have h1 : N z < n := ((le_abs_self _).trans (hB z hz)).trans_lt hn
    filter_upwards [(hN.contMDiffOn.continuousOn.continuousAt
      (isOpen_punctured.mem_nhds (hK hz))).eventually_lt_const h1] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- A continuous function that is zero at the punctures is small off a compact set. -/
theorem isCompact_setOf_le_norm [CompactSpace v.Domain] (hg : Continuous g)
    (h0 : ∀ p ∈ v.punctures, g p = 0) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z | ε ≤ ‖g z‖} ∧ {z | ε ≤ ‖g z‖} ⊆ v.interior :=
  ⟨(isClosed_le continuous_const hg.norm).isCompact, fun z (hz : ε ≤ ‖g z‖) h => by
    rw [h0 z h, norm_zero] at hz
    exact hz.not_gt hε⟩

/-- The function `g` is continuous and zero at the punctures, and smooth off them. -/
structure IsVanishing (g : v.Domain → ℂ) : Prop where
  continuous : Continuous g
  eq_zero (p : v.Domain) : p ∈ v.punctures → g p = 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior

namespace IsVanishing

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

include hX in
/-- **Vanishing functions are limits of test functions.** -/
theorem exists_tests (hg : IsVanishing g) : ∃ f : ℕ → v.Domain → ℂ,
    (∀ n, f n ∈ surfaceTests v) ∧ TendstoUniformly f g atTop ∧
      (Continuous (surfaceOperator v X 0 g) →
        TendstoUniformly (fun n => surfaceOperator v X 0 (f n)) (surfaceOperator v X 0 g)
          atTop) := by
  obtain ⟨χ, C, h1, h2, h3, h4, h5⟩ := exists_cutoffs hX
  have h1' (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (χ n z : ℂ)) v.interior :=
    ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (h1 n)
  have h3' (n : ℕ) (z : v.Domain) : |χ n z - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [(h3 n z).1], by linarith [(h3 n z).2]⟩
  have key (n : ℕ) (z : v.Domain) (h : v.Domain → ℂ) : ‖χ n z * h z - h z‖ ≤ ‖h z‖ := by
    rw [← sub_one_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h6 := h3' n z
    rwa [← Real.norm_eq_abs, ← norm_real, ofReal_sub, ofReal_one] at h6
  refine ⟨fun n z => χ n z * g z, fun n => ⟨((h1 n).smul hg.contMDiffOn).congr fun z _ =>
    (real_smul ..).symm, fun p hp => ?_⟩, Metric.tendstoUniformly_iff.2 fun ε hε => ?_,
      fun hP => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.1 (h2 n p hp)] with z hz
    by_cases hzp : z = p
    · simp [hzp, hg.eq_zero p hp]
    · simp [hz hzp]
  · obtain ⟨hK, hKi⟩ := isCompact_setOf_le_norm hg.continuous hg.eq_zero hε
    filter_upwards [h5 _ hKi hK] with n hn z
    rw [dist_comm, dist_eq_norm]
    by_cases hz : ε ≤ ‖g z‖
    · simpa [(hn z hz).eq_of_nhds] using hε
    · exact (key n z g).trans_lt (not_le.1 hz)
  · have hC : 0 < |C| + 2 := by positivity
    have hε' : 0 < ε / (|C| + 2) := by positivity
    obtain ⟨hK, hKi⟩ := isCompact_setOf_le_norm hg.continuous hg.eq_zero hε'
    obtain ⟨hK', hKi'⟩ := isCompact_setOf_le_norm hP
      (fun p hp => surfaceOperator_of_mem_punctures hp) hε'
    filter_upwards [h5 _ (union_subset hKi hKi') (hK.union hK')] with n hn z
    rw [dist_comm, dist_eq_norm, surfaceOperator_mul
      (fun z hz => mdifferentiableAt_of_contMDiffOn hg.contMDiffOn hz)
      (fun z hz => mdifferentiableAt_of_contMDiffOn (h1' n) hz), add_sub_right_comm]
    by_cases hzp : z ∈ v.punctures
    · simpa [surfaceOperator_of_mem_punctures hzp] using hε
    by_cases hz : z ∈ {z | ε / (|C| + 2) ≤ ‖g z‖} ∪
      {z | ε / (|C| + 2) ≤ ‖surfaceOperator v X 0 g z‖}
    · have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (χ n z : ℂ)) z (0 : ℂ →L[ℝ] ℂ) :=
        (hasMFDerivAt_const (1 : ℂ) z).congr_of_eventuallyEq ((hn z hz).mono fun y hy => by
          simp [hy])
      rw [surfaceOperator_eq hzp h6, (hn z hz).eq_of_nhds]
      simpa using hε
    · obtain ⟨h6, h7⟩ := not_or.1 hz
      have h8 := (h4 n z hzp).trans (le_abs_self C)
      have h9 := mul_le_mul h8 (not_le.1 h6).le (norm_nonneg _) (abs_nonneg C)
      have h10 := (key n z (surfaceOperator v X 0 g)).trans (not_le.1 h7).le
      have h11 : (|C| + 2) * (ε / (|C| + 2)) = ε := by field_simp
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul]
      nlinarith

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
theorem exists_bound (hg : Continuous g) : ∃ C, ∀ z, ‖g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun z => hC z (mem_univ z)⟩

theorem mem_values (hg : IsVanishing g) :
    BoundedMap.mk g (exists_bound hg.continuous) ∈ (testSpace hX).values := by
  obtain ⟨f, h1, h2, -⟩ := hg.exists_tests hX
  exact mem_closure_of_tendsto (b := atTop) (f := fun n => (testSpace hX).value ⟨f n, h1 n⟩)
    (BoundedMap.tendsto_iff.2 h2) (.of_forall fun n => ⟨_, rfl⟩)

theorem mem_fields (hg : IsVanishing g) (hP : Continuous (surfaceOperator v X 0 g)) :
    (BoundedMap.mk g (exists_bound hg.continuous),
      BoundedMap.mk (surfaceOperator v X 0 g) (exists_bound hP)) ∈ (testSpace hX).fields := by
  obtain ⟨f, h1, h2, h3⟩ := hg.exists_tests hX
  exact mem_closure_of_tendsto (b := atTop) (f := fun n => (testSpace hX).graph ⟨f n, h1 n⟩)
    ((BoundedMap.tendsto_iff.2 h2).prodMk_nhds (BoundedMap.tendsto_iff.2 (h3 hP)))
    (.of_forall fun n => ⟨_, rfl⟩)

end IsVanishing

end FarFloer.Taubes
