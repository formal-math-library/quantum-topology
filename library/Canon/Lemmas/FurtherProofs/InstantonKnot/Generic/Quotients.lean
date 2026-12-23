/-
Difference quotients of critical connections near one without parallel sections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugedQuotients
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeSplit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NoParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CombinationQuotients
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.QuotientLimits

/-!
# Difference quotients of critical connections

Let critical connections of sums of given cylinder functions tend to a critical connection `B₀`
without parallel sections, none of them being equivalent to it with the same coefficients.  After
automorphisms the differences, divided by their size, tend along a subsequence to a non-zero
solution of the linearised equation at `B₀`.  The size is the least distance over all automorphisms,
so the limit cannot vanish.

## Main results

* `FurtherProofs.InstantonKnot.exists_quotient_limit`: the difference quotients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb GaugeAnalysis SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A}
  {s : Finset (Patch A)} {U w : Set M} (g : BifoldMetric A) {L : SpinLift P (U \ (∅ ∪ w))} {N : ℕ}
  (D : Fin N → CylinderDatum A U w)

/-- **Difference quotients of critical connections.** -/
theorem exists_quotient_limit (hA : A.IsOriented)
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) {c : ℕ → Fin N → ℝ} {c₀ : Fin N → ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) {B : ℕ → FrameOneForm A} {B₀ : FrameOneForm A}
    (hB₀ : B₀ ∈ criticalForms g (combination D c₀) L) (hpar : HasNoParallel P B₀)
    (hB : ∀ n, B n ∈ criticalForms g (combination D (c n)) L)
    (htend : ∀ a ∈ s, ∀ μ, TendstoUniformlyOn (fun n => a.pullForm (B n) μ) (a.pullForm B₀ μ)
      atTop (cube 3 (1 / 2)))
    (hne : ∀ n, c n = c₀ → ∀ τ, P.IsBundleIso P τ → L.IsCompatible L (U \ (∅ ∪ w)) τ →
      Marking.carriedForm τ (B n) ≠ B₀) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → FrameZeroForm A) (δ : ℕ → ℝ) (m : Fin N → ℝ) (b : FrameOneForm A),
      StrictMono φ ∧ (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => (δ n)⁻¹ • (c (φ n) - c₀)) atTop (𝓝 m) ∧ P.IsOneForm b ∧
      (∀ i μ, ∀ x ∈ A.domain i, TendstoNear atTop (fun n y => ((δ n)⁻¹ •
        (Marking.carriedForm (τ n) (B (φ n)) - B₀)) i y μ) (fun y => b i y μ) x) ∧
      (m = 0 → b ≠ 0) ∧ (∀ i, ∀ x ∈ A.domain i, covAdjoint g B₀ b i x = 0) ∧
      ∀ i, ∀ x ∈ A.domain i, ∀ μ, starTwo g (covCurl B₀ b) i x μ +
        (combination D c₀).gradientDeriv g L B₀ b i x μ +
          ∑ j, m j • Perturbation.gradient [(1, D j)] g L B₀ i x μ = 0 := by
  -- the bounds of the differences over all automorphisms
  set S : ℕ → Set ℝ := fun n => {r | 0 ≤ r ∧ ‖c n - c₀‖ ≤ r ∧ ∃ τ, P.IsBundleIso P τ ∧
    L.IsCompatible L (U \ (∅ ∪ w)) τ ∧
      IsPatchBound (s : Set (Patch A)) (Marking.carriedForm τ (B n) - B₀) r}
  have hS0 : ∀ n, ∀ r ∈ S n, 0 ≤ r := fun n r hr => hr.1
  have hcar1 : ∀ n, Marking.carriedForm (fun _ _ => 1) (B n) = B n := fun n =>
    (eq_carriedForm_of_carries (fun _ _ _ => FlatModel.isRotation_one) (hB n).1.2.1
      (BifoldConnection.carries_refl (B n))).symm
  have hev : ∀ ε > 0, ∀ᶠ n in atTop, ε ∈ S n := fun ε hε => by
    have h1 : ∀ᶠ n in atTop, ∀ a ∈ s, ∀ μ, ∀ x ∈ cube 3 (1 / 2),
        dist (a.pullForm B₀ μ x) (a.pullForm (B n) μ x) < ε := (Finset.eventually_all s).2
      fun a ha => eventually_all.2 fun μ => Metric.tendstoUniformlyOn_iff.1 (htend a ha μ) ε hε
    filter_upwards [h1, Metric.tendsto_nhds.1 hc ε hε] with n hn hn'
    refine ⟨hε.le, by rw [← dist_eq_norm]; exact hn'.le, fun _ _ => 1,
      BifoldConnection.isBundleIso_refl P, BifoldConnection.isCompatible_refl L,
      fun a ha x hx μ => ?_⟩
    rw [hcar1, a.pullForm_sub, ← dist_eq_norm, dist_comm]
    exact (hn a ha μ x hx).le
  have hpos : ∀ n, (S n).Nonempty → 0 < sInf (S n) := fun n hne' =>
    (Real.sInf_nonneg (hS0 n)).lt_of_ne' fun h0 => by
      have hlt : ∀ k : ℕ, ∃ r ∈ S n, r < 1 / (k + 1 : ℝ) := fun k =>
        exists_lt_of_csInf_lt hne' (h0 ▸ Nat.one_div_pos_of_nat)
      choose r hr hrlt using hlt
      choose hr0 hrc τ hiso hcompat hrb using hr
      have hc0 : c n = c₀ := sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
        tendsto_one_div_add_atTop_nhds_zero_nat fun k => (hrc k).trans (hrlt k).le))
      obtain ⟨σ, hσ, hσc, hcomp⟩ := exists_gaugeLimit (l := (atTop : Filter ℕ))
        (MarkedExamples.isOpen_range L) hB₀.1.1 (hB n).1.1 hiso hcompat fun i C hC hCs ε hε => by
          obtain ⟨K, hK0, hK⟩ := exists_bound_chart (S := (∅ : Set M))
            (s := (s : Set (Patch A))) (fun p _ => hs p) P i hC
              fun y hy => Marking.isRegularPoint_of_mem_domain (hCs hy)
          have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
          rw [mul_zero] at ht
          filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x hx μ
          have h1 := hK _ _ (isOneForm_sub (Marking.isConnection_carriedForm (hiso k) (hB n).1)
            hB₀.1) (hr0 k) (hrb k) x hx μ
          simp only [Pi.sub_apply, Marking.carriedForm, if_pos (hCs hx), sub_mul] at h1
          exact (h1.trans (mul_le_mul_of_nonneg_left (hrlt k).le hK0)).trans_lt hk
      exact hne n hc0 σ hσ hcomp (eq_carriedForm_of_carries hσ.2.1 hB₀.1.2.1 hσc).symm
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev 1 one_pos)
  set φ₀ : ℕ → ℕ := fun k => n₀ + k
  have hφ₀ : Tendsto φ₀ atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k n₀) tendsto_id
  have hne' : ∀ k, (S (φ₀ k)).Nonempty := fun k => ⟨1, hn₀ _ (Nat.le_add_right _ _)⟩
  set δ : ℕ → ℝ := fun k => sInf (S (φ₀ k))
  have hδ : ∀ k, 0 < δ k := fun k => hpos _ (hne' k)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hφ₀.eventually (hev (ε / 2) (half_pos hε))] with k hk
    rw [Real.dist_0_eq_abs, abs_of_pos (hδ k)]
    exact (csInf_le ⟨0, hS0 _⟩ hk).trans_lt (half_lt_self hε)
  have hlt : ∀ k, ∃ r ∈ S (φ₀ k), r < 2 * δ k := fun k =>
    exists_lt_of_csInf_lt (hne' k) (show δ k < 2 * δ k by linarith [hδ k])
  choose r hr hrlt using hlt
  choose hr0 hrc τ hiso hcompat hrb using hr
  set e : ℕ → ℝ := fun k => 2 * δ k
  have he : ∀ k, 0 < e k := fun k => mul_pos two_pos (hδ k)
  have he0 : Tendsto e atTop (𝓝 0) := by simpa using hδ0.const_mul 2
  -- the differences are small with all derivatives after automorphisms
  set C : ℕ → FrameOneForm A := fun k => Marking.carriedForm (τ k) (B (φ₀ k))
  have hC : ∀ k, C k ∈ criticalForms g (combination D (c (φ₀ k))) L := fun k =>
    mem_criticalSet_carriedForm (hB _) (hiso k) (hcompat k)
  have hbd : ∀ k, IsPatchBound (s : Set (Patch A)) (C k - B₀) (e k) := fun k a ha x hx μ =>
    (hrb k a ha x hx μ).trans (hrlt k).le
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto c hc).exists_norm_le
  have hcK : ∀ k j, |c (φ₀ k) j| ≤ K := fun k j =>
    (norm_le_pi_norm (c (φ₀ k)) j).trans (hK _ (mem_range_self _))
  have hce : ∀ k, ‖(e k)⁻¹ • (c (φ₀ k) - c₀)‖ ≤ 1 := fun k => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (he k).le, inv_mul_le_iff₀ (he k), mul_one]
    exact (hrc k).trans (hrlt k).le
  choose u hu using fun a : Patch A => a.exists_isGauge hB₀.1
  choose u' hu' using fun n (a : Patch A) => a.exists_isGauge (hC n).1
  obtain ⟨n₁, σ, hσ, hσb⟩ := exists_quotient_bounded hs hB₀.1 (fun n => (hC n).1) he hbd hu hu'
    (fun k => isBoundedFamily_critical_combination (s := (s : Set (Patch A))) hs g L D hcK hC
      (fun n a _ => hu' n a) k |> fun h a ha r hr μ => (h a ha r hr μ).1)
    (isBoundedFamily_quotient_combination (s := (s : Set (Patch A))) hs g L D hcK
      (e := fun k => (e k)⁻¹) (K' := 1)
      (fun k j => (norm_le_pi_norm ((e k)⁻¹ • (c (φ₀ k) - c₀)) j).trans (hce k)) hB₀ hC
      (fun a _ => hu a) (fun n a _ => hu' n a) fun a _ μ r hr =>
        isBoundedFamily_pull_quotient hs hB₀.1 (fun n => (hC n).1) he hbd a μ hr) L he0
  -- a subsequence of the quotients converges
  set φ₁ : ℕ → ℕ := fun k => n₁ + k
  have hφ₁ : Tendsto φ₁ atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k n₁) tendsto_id
  obtain ⟨φ₂, θ, b, hφ₂, hθ, hb, hbc, hnear⟩ := exists_coclosed_quotient g L hs hB₀.1
    (fun b hb => exists_covAdjoint_sub_covDeriv_eq_zero g hA hB₀.1
      (fun γ hγ h => hpar γ hγ fun i x hx μ => congrFun (h i x hx) μ) hb)
    (fun k => Marking.isConnection_carriedForm (hσ k).1 (hC (φ₁ k)).1) (fun k => he (φ₁ k))
    (he0.comp hφ₁) hσb
  obtain ⟨m, -, φ₃, hφ₃, hm⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := 1))
    (fun k => mem_closedBall_zero_iff.2 (hce (φ₁ (φ₂ k))))
  set κ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k))
  have hκ : Tendsto κ atTop atTop := hφ₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  set ρ : ℕ → FrameZeroForm A := fun k i x =>
    θ (φ₃ k) i x * (σ (φ₂ (φ₃ k)) i x * τ (κ k) i x)
  have hστ := fun k => BifoldConnection.isBundleIso_trans (hiso (κ k)) (hσ (φ₂ (φ₃ k))).1
  have hρ : ∀ k, P.IsBundleIso P (ρ k) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (ρ k) := fun k =>
    ⟨BifoldConnection.isBundleIso_trans (hστ k) (hθ _).1,
      BifoldConnection.isCompatible_trans (hθ _).1 subset_rfl (BifoldConnection.isCompatible_trans
        (hσ _).1 subset_rfl (hcompat _) (hσ _).2) (hθ _).2⟩
  have hcar : ∀ k, Marking.carriedForm (ρ k) (B (φ₀ (κ k))) = Marking.carriedForm (θ (φ₃ k))
      (Marking.carriedForm (σ (φ₂ (φ₃ k))) (C (κ k))) := fun k => by
    rw [carriedForm_carriedForm (hiso (κ k)) (hσ _).1, carriedForm_carriedForm (hστ k) (hθ _).1]
  set q : ℕ → FrameOneForm A := fun k =>
    (e (κ k))⁻¹ • (Marking.carriedForm (ρ k) (B (φ₀ (κ k))) - B₀)
  have hqnear : ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun k y => q k i y μ) (fun y => b i y μ) x := fun i μ x hx =>
    (hnear i μ x hx).comp_tendsto hφ₃.tendsto_atTop
      (Eventually.of_forall fun k => by simp only [q, hcar]; rfl)
  have hcrit : ∀ k, Marking.carriedForm (ρ k) (B (φ₀ (κ k))) ∈
      criticalForms g (combination D (c (φ₀ (κ k)))) L := fun k =>
    mem_criticalSet_carriedForm (hB _) (hρ k).1 (hρ k).2
  have hq : ∀ k, P.IsOneForm (q k) := fun k => isOneForm_smul _ (isOneForm_sub (hcrit k).1 hB₀.1)
  refine ⟨fun k => φ₀ (κ k), ρ, fun k => e (κ k), m, b, fun k l h => ?_, hρ, fun k => he _,
    he0.comp hκ, hm, hb, hqnear, fun hm0 hb0 => ?_, hbc, fun i x hx μ =>
      linearised_combination g L hs hb hq (fun k => he (κ k)) (he0.comp hκ) hqnear hx μ D
        (hc.comp (hφ₀.comp hκ)) hm hB₀ fun k => ?_⟩
  · exact Nat.add_lt_add_left (Nat.add_lt_add_left (hφ₂ (hφ₃ h)) n₁) n₀
  · -- the limit is not zero, as the size is the least distance
    have h1 : ∀ᶠ k in atTop, ∀ a ∈ s, ∀ ν, ∀ y ∈ cube 3 1, ‖a.pullForm (q k) ν y‖ ≤ 1 / 4 :=
      (Finset.eventually_all s).2 fun a _ => eventually_all.2 fun ν => by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (a.tendstoUniformlyOn_pullForm
          (fun d y hy => hqnear a.index d y hy) ν) (1 / 4) (by norm_num)] with k hk y hy
        have := hk y hy
        rw [hb0, dist_comm, dist_eq_norm] at this
        simpa [Patch.pullForm, formPotential_apply] using this.le
    obtain ⟨k, hk, hk'⟩ := (h1.and (Metric.tendsto_nhds.1 hm (1 / 4) (by norm_num))).exists
    rw [hm0, dist_zero_right, Function.comp_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg (he _).le, inv_mul_lt_iff₀ (he _)] at hk'
    have h2 : e (κ k) * (1 / 4) ∈ S (φ₀ (κ k)) := by
      refine ⟨by have := he (κ k); positivity, hk'.le, ρ k, (hρ k).1, (hρ k).2,
        fun a ha y hy ν => ?_⟩
      have h3 := hk a ha ν y (cube_mono (by norm_num) hy)
      rwa [Patch.pullForm_smul, norm_smul, norm_inv, Real.norm_of_nonneg (he _).le,
        inv_mul_le_iff₀ (he _)] at h3
    have h4 : δ (κ k) ≤ e (κ k) * (1 / 4) := csInf_le ⟨0, hS0 _⟩ h2
    have h5 : e (κ k) = 2 * δ (κ k) := rfl
    linarith [hδ (κ k)]
  · rw [smul_inv_smul₀ (he _).ne', add_sub_cancel]
    exact hcrit k

end FurtherProofs.InstantonKnot

end
