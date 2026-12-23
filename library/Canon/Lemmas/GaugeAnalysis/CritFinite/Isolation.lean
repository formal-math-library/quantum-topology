/-
Non-degenerate critical connections are isolated up to gauge of determinant one.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.FiniteCriticalClass
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimit
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationKernel
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationRegular
import Canon.Lemmas.GaugeAnalysis.CritFinite.NondegenerateParallel

/-!
# Isolation of non-degenerate critical connections

Suppose critical connections of one marked bundle tend to a non-degenerate one uniformly on the
patches.  The infimum of their distances from it over automorphisms compatible with the marking
tends to zero.  Were it positive along a subsequence, near minimisers would have differences
bounded by it with all derivatives, and linearising the equation would give an automorphism that
halves the distance.  So it is zero eventually, and then a limit of automorphisms carries the
connection to the limit.

## Main results

* `GaugeAnalysis.eventually_exists_carries`: the isolation.
* `GaugeAnalysis.hasIsolatedCritical`: isolation for Floer data.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U w : Set M}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **Isolation.**  Critical connections of one marked bundle that tend to a non-degenerate one
uniformly on the patches are eventually carried to it by automorphisms compatible with the
marking, where one-forms split by the covariant derivative along it. -/
theorem eventually_exists_carries {A : BifoldAtlas 3 I M (∅ : Set M)}
    {g : BifoldMetric A} {π : Perturbation A U w} {s : Finset (Patch A)}
    (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation g π (s : Set (Patch A))) {Q : BifoldBundle A}
    {L : SpinLift Q (U \ (∅ ∪ w))} {B : FrameOneForm A} (hB : B ∈ criticalForms g π L)
    (hnd : IsNondegenerate g π L B)
    (hsplit : ∀ b, Q.IsOneForm b → ∃ γ, Q.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
      covAdjoint g B (fun i x μ => b i x μ - covDeriv B γ i x μ) i x = 0)
    {B' : ℕ → FrameOneForm A} (hB' : ∀ n, B' n ∈ criticalForms g π L)
    (htend : ∀ a ∈ s, ∀ μ,
      TendstoUniformlyOn (fun n => a.pullForm (B' n) μ) (a.pullForm B μ) atTop (cube 3 (1 / 2))) :
    ∀ᶠ n in atTop, ∃ τ, Q.IsBundleIso Q τ ∧ Carries τ B (B' n) ∧
      L.IsCompatible L (U \ (∅ ∪ w)) τ := by
  set D : ℕ → Set ℝ := fun n => {N | 0 ≤ N ∧ ∃ τ, Q.IsBundleIso Q τ ∧
    L.IsCompatible L (U \ (∅ ∪ w)) τ ∧
      IsPatchBound (s : Set (Patch A)) (Marking.carriedForm τ (B' n) - B) N}
  have hD0 : ∀ n, ∀ N ∈ D n, 0 ≤ N := fun n N hN => hN.1
  have hcar1 : ∀ n, Marking.carriedForm (fun _ _ => 1) (B' n) = B' n := fun n =>
    (eq_carriedForm_of_carries (fun _ _ _ => FlatModel.isRotation_one) (hB' n).1.2.1
      (BifoldConnection.carries_refl (B' n))).symm
  have hev : ∀ ε > 0, ∀ᶠ n in atTop, ε ∈ D n := fun ε hε => by
    have h1 : ∀ᶠ n in atTop, ∀ a ∈ s, ∀ μ, ∀ x ∈ cube 3 (1 / 2),
        dist (a.pullForm B μ x) (a.pullForm (B' n) μ x) < ε := (Finset.eventually_all s).2
      fun a ha => eventually_all.2 fun μ => Metric.tendstoUniformlyOn_iff.1 (htend a ha μ) ε hε
    filter_upwards [h1] with n hn
    refine ⟨hε.le, fun _ _ => 1, BifoldConnection.isBundleIso_refl Q,
      BifoldConnection.isCompatible_refl L, fun a ha x hx μ => ?_⟩
    rw [hcar1, a.pullForm_sub, ← dist_eq_norm, dist_comm]
    exact (hn a ha μ x hx).le
  have hzero : ∀ n, (D n).Nonempty → sInf (D n) = 0 →
      ∃ τ, Q.IsBundleIso Q τ ∧ Carries τ B (B' n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) τ := by
    intro n hne h0
    have hlt : ∀ k : ℕ, ∃ N ∈ D n, N < 1 / (k + 1 : ℝ) := fun k =>
      exists_lt_of_csInf_lt hne (h0 ▸ Nat.one_div_pos_of_nat)
    choose N hN hNlt using hlt
    choose hN0 τ hiso hcompat hNb using hN
    obtain ⟨σ, hσ, hc, hcomp⟩ := exists_gaugeLimit (l := (atTop : Filter ℕ))
      (MarkedExamples.isOpen_range L) hB.1.1 (hB' n).1.1 hiso hcompat fun i C hC hCs ε hε => by
        obtain ⟨K, hK0, hK⟩ := exists_bound_chart (S := (∅ : Set M)) (fun p _ => hcov p) Q i hC
          fun y hy => Marking.isRegularPoint_of_mem_domain (hCs hy)
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
        rw [mul_zero] at ht
        filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x hx μ
        have h1 := hK _ _ (isOneForm_sub (Marking.isConnection_carriedForm (hiso k) (hB' n).1) hB.1)
          (hN0 k) (hNb k) x hx μ
        simp only [Pi.sub_apply, Marking.carriedForm, if_pos (hCs hx), sub_mul] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left (hNlt k).le hK0)).trans_lt hk
    exact ⟨_, isBundleIso_star hσ, BifoldConnection.carries_symm hσ.1 hσ.2.1 hc,
      BifoldConnection.isCompatible_symm hσ hcomp⟩
  by_contra hnot
  obtain ⟨φ, hφ, hφD⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hnot).and_eventually (hev 1 one_pos))
  set δ : ℕ → ℝ := fun k => sInf (D (φ k))
  have hne : ∀ k, (D (φ k)).Nonempty := fun k => ⟨1, (hφD k).2⟩
  have hδ : ∀ k, 0 < δ k := fun k =>
    (Real.sInf_nonneg (hD0 _)).lt_of_ne fun h0 => (hφD k).1 (hzero _ (hne k) h0.symm)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually (hev (ε / 2) (half_pos hε)))
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_pos (hδ k)]
    exact ((csInf_le ⟨0, hD0 _⟩ (hN k hk.le)).trans_lt (half_lt_self hε))
  have hlt : ∀ k, ∃ N ∈ D (φ k), N < 2 * δ k := fun k =>
    exists_lt_of_csInf_lt (hne k) (show δ k < 2 * δ k by linarith [hδ k])
  choose N hN hNlt using hlt
  choose hN0 τ hiso hcompat hNb using hN
  have he0 : Tendsto (fun k => 2 * δ k) atTop (𝓝 0) := by simpa using hδ0.const_mul 2
  have hcrit : ∀ k, Marking.carriedForm (τ k) (B' (φ k)) ∈ criticalForms g π L := fun k =>
    mem_criticalSet_carriedForm (hB' _) (hiso k) (hcompat k)
  obtain ⟨m, σ, hσ, hbd⟩ := exists_gauge_quotient_bounded hcov h hB hcrit
    (fun k => mul_pos two_pos (hδ k))
    (fun k a ha x hx μ => (hNb k a ha x hx μ).trans (hNlt k).le) he0
  obtain ⟨k, θ, hθ, hθc, hθb⟩ := exists_patchBound_le_of_quotient s.finite_toSet
    (fun p _ => hcov p) h hB hnd hsplit
    (fun k => mem_criticalSet_carriedForm (hcrit (m + k)) (hσ k).1 (hσ k).2)
    (fun k => mul_pos two_pos (hδ (m + k)))
    (he0.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k m) tendsto_id))
    (fun a ha μ j => hbd a ha μ j) (show (0 : ℝ) < 1 / 4 by norm_num)
  set ρ : FrameZeroForm A := fun i x => θ i x * (σ k i x * τ (m + k) i x)
  have hστ := BifoldConnection.isBundleIso_trans (hiso (m + k)) (hσ k).1
  have hρ : Q.IsBundleIso Q ρ := BifoldConnection.isBundleIso_trans hστ hθ
  have hρc : Carries ρ (B' (φ (m + k))) (Marking.carriedForm θ
      (Marking.carriedForm (σ k) (Marking.carriedForm (τ (m + k)) (B' (φ (m + k)))))) :=
    BifoldConnection.carries_trans hστ.1 hθ.1
      (BifoldConnection.carries_trans (hiso (m + k)).1 (hσ k).1.1
        (Marking.carries_carriedForm (hiso (m + k))) (Marking.carries_carriedForm (hσ k).1))
      (Marking.carries_carriedForm hθ)
  have hmem : δ (m + k) / 2 ∈ D (φ (m + k)) := by
    refine ⟨(half_pos (hδ _)).le, ρ, hρ, BifoldConnection.isCompatible_trans hθ subset_rfl
      (BifoldConnection.isCompatible_trans (hσ k).1 subset_rfl (hcompat _) (hσ k).2) hθc, ?_⟩
    rw [← eq_carriedForm_of_carries hρ.2.1
      (fun i x hx => funext fun μ => by simp [Marking.carriedForm, hx]) hρc,
      show δ (m + k) / 2 = 1 / 4 * (2 * δ (m + k)) by ring]
    exact hθb
  linarith [csInf_le ⟨0, hD0 _⟩ hmem, hδ (m + k)]

/-- **Non-degenerate critical connections of Floer data are isolated**, where the one-forms split
by the covariant derivative along connections without covariant constant sections. -/
theorem hasIsolatedCritical (a : FloerData I (∅ : Set M) U w) {s : Finset (Patch a.atlas)}
    (hcov : ∀ p : M, ∃ b ∈ s, p ∈ b.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas)))
    (hsplit : ∀ (Q : BifoldBundle a.atlas) (B : FrameOneForm a.atlas), Q.IsConnection B →
      (∀ γ, Q.IsZeroForm γ → (∀ i, ∀ x ∈ a.atlas.domain i, covDeriv B γ i x = 0) → γ = 0) →
      ∀ b, Q.IsOneForm b → ∃ γ, Q.IsZeroForm γ ∧ ∀ i, ∀ x ∈ a.atlas.domain i,
        covAdjoint a.metric B (fun i x μ => b i x μ - covDeriv B γ i x μ) i x = 0) :
    HasIsolatedCritical a (s : Set (Patch a.atlas)) :=
  fun Q _L _ B _B' hB hnd hB' htend => eventually_exists_carries hcov h hB hnd
    (hsplit Q B hB.1 fun _γ hγ hpar => eq_zero_of_covDeriv_eq_zero hnd hγ hpar) hB'
    fun p hp μ => htend p hp μ _ (by norm_num)

end GaugeAnalysis

end
