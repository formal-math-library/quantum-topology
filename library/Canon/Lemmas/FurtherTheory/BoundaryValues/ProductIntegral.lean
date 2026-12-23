/-
Solutions of `k' = k c` stay in a closed subgroup when the coefficients lie in its Lie algebra.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Analysis.OneParameterLift

/-!
# Product integrals in closed subgroups

Let `S` be a closed submonoid of a complete normed algebra. A solution of `k' = k c` on `[0, 1]`
with `k 0 = 1` is the limit of the products of the exponentials `exp (c (j / N) / N)`, so it ends
in `S` when the coefficients lie in the Lie algebra of `S`. In the other direction the velocity at
the time `0` of a curve in `S` that starts at `1` generates a semigroup in `S`.

## Main statements

* `FurtherTheory.BoundaryValues.mem_of_hasDerivWithinAt_mul`: the solution ends in `S`.
* `FurtherTheory.BoundaryValues.exp_smul_mem_of_hasDerivWithinAt`: the semigroup of a velocity lies
  in `S`.
-/

open Set Filter Topology

namespace FurtherTheory.BoundaryValues

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Multiplication by `exp X` on the right multiplies norms by at most the exponential of the norm
of `X`. -/
theorem norm_mul_exp_le (y X : 𝔸) : ‖y * NormedSpace.exp X‖ ≤ ‖y‖ * Real.exp ‖X‖ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y * NormedSpace.exp (s • X))
      (y * NormedSpace.exp (t • X) * X) t := fun t => by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).const_mul y
    rwa [← mul_assoc] at h
  have h := BoundedLinearEquation.norm_le hd (M := ‖X‖)
    (fun t => (norm_mul_le _ _).trans (mul_comm _ _).le) 1
  simpa using h

/-- A solution of `k' = k c` on `[0, 1]` with `k 0 = 1` ends in the closed submonoid `S` when the
continuous coefficients lie in the Lie algebra of `S`. -/
theorem mem_of_hasDerivWithinAt_mul {S : Submonoid 𝔸} (hS : IsClosed (S : Set 𝔸)) {c k : ℝ → 𝔸}
    (hc : ContinuousOn c (Icc 0 1)) (hcS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Gauge.lieAlgebra S)
    (h0 : k 0 = 1) (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k (k t * c t) (Icc 0 1) t) :
    k 1 ∈ S := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hkc : ContinuousOn k (Icc 0 1) := fun t ht => (hk t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  -- the defect of the exponentials, uniformly small near the diagonal
  let D : ℝ × ℝ → 𝔸 := fun p =>
    k p.2 * c p.2 - k p.1 * NormedSpace.exp ((p.2 - p.1) • c p.1) * c p.1
  have hfst : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun p hp => hp.1
  have hsnd : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun p hp => hp.2
  have hD : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1) := by
    have hc1 := hc.comp continuousOn_fst hfst
    have hc2 := hc.comp continuousOn_snd hsnd
    have hk1 := hkc.comp continuousOn_fst hfst
    have hk2 := hkc.comp continuousOn_snd hsnd
    refine (hk2.mul hc2).sub ((hk1.mul ?_).mul hc1)
    exact (NormedSpace.exp_continuous (𝔸 := 𝔸)).comp_continuousOn
      ((continuousOn_snd.sub continuousOn_fst).smul hc1)
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hD
  have hstep : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ 1 → s - t < δ →
      ‖k s - k t * NormedSpace.exp ((s - t) • c t)‖ ≤ ε * (s - t) := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
    refine ⟨δ, hδ, fun t s ht hts hs hst => ?_⟩
    have hg : ∀ r ∈ Icc t s, HasDerivWithinAt
        (fun u => k u - k t * NormedSpace.exp ((u - t) • c t)) (D (t, r)) (Icc t s) r := by
      intro r hr
      have h1 := (hk r ⟨ht.trans hr.1, hr.2.trans hs⟩).mono (Icc_subset_Icc ht hs)
      have h2 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (c t) (r - t)).comp_sub_const
        r t).const_mul (k t)
      rw [← mul_assoc] at h2
      exact h1.sub h2.hasDerivWithinAt
    have hb : ∀ r ∈ Ico t s, ‖D (t, r)‖ ≤ ε := by
      intro r hr
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht, hts.trans hs⟩
      have h' := h (t, r) ⟨htI, ht.trans hr.1, hr.2.le.trans hs⟩ (t, t) ⟨htI, htI⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 hr.1)]
        linarith [hr.2])
      have hz : D (t, t) = 0 := by simp [D]
      rw [hz, dist_zero_right] at h'
      exact h'.le
    have := norm_image_sub_le_of_norm_deriv_le_segment' hg hb s ⟨hts, le_rfl⟩
    simpa using this
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  -- products of exponentials approximate the solution
  refine hS.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set η := ε / (2 * Real.exp K) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hst⟩ := hstep η hη0
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have key : ∀ i : ℕ, i ≤ N → ∃ p ∈ S,
      ‖k (i / N) - p‖ ≤ η * (i / N) * Real.exp (K * (i / N)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨1, S.one_mem, by simp [h0]⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, hpk⟩ := ih (Nat.le_of_succ_le hi)
      have hiN : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i / N := by positivity
      have hsub : ((i + 1 : ℕ) : ℝ) / N - i / N = 1 / N := by push_cast; ring
      have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by
        rw [← sub_nonneg, hsub]; positivity
      have hmem : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨hi0, hle.trans hiN⟩
      have h1 := hst _ _ hi0 hle hiN (by rwa [hsub])
      rw [hsub] at h1
      refine ⟨p * NormedSpace.exp ((1 / (N : ℝ)) • c (i / N)),
        S.mul_mem hp (hcS _ hmem (1 / (N : ℝ))), ?_⟩
      have h2 := norm_mul_exp_le (k (i / N) - p) ((1 / (N : ℝ)) • c (i / N))
      have h3 : ‖(1 / (N : ℝ)) • c (i / N)‖ ≤ K * (1 / N) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hK _ hmem) (by positivity)
      have h4 : K * (((i + 1 : ℕ) : ℝ) / N) = K * (i / N) + K * (1 / N) := by push_cast; ring
      calc ‖k (((i + 1 : ℕ) : ℝ) / N) - p * NormedSpace.exp ((1 / (N : ℝ)) • c (i / N))‖
          = ‖(k (((i + 1 : ℕ) : ℝ) / N) -
                k (i / N) * NormedSpace.exp ((1 / (N : ℝ)) • c (i / N))) +
              (k (i / N) - p) * NormedSpace.exp ((1 / (N : ℝ)) • c (i / N))‖ := by
            congr 1; noncomm_ring
        _ ≤ η * (1 / N) + η * (i / N) * Real.exp (K * (i / N)) * Real.exp (K * (1 / N)) := by
            refine (norm_add_le _ _).trans (add_le_add h1 (h2.trans ?_))
            exact mul_le_mul hpk (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)
        _ ≤ η * (1 / N) * Real.exp (K * (((i + 1 : ℕ) : ℝ) / N)) +
              η * (i / N) * Real.exp (K * (((i + 1 : ℕ) : ℝ) / N)) := by
            rw [mul_assoc (η * (i / N)), ← Real.exp_add, ← h4]
            refine add_le_add_left (le_mul_of_one_le_right (by positivity) ?_) _
            exact Real.one_le_exp (by positivity)
        _ = η * (((i + 1 : ℕ) : ℝ) / N) * Real.exp (K * (((i + 1 : ℕ) : ℝ) / N)) := by
            push_cast; ring
  obtain ⟨p, hp, hpk⟩ := key N le_rfl
  refine ⟨p, hp, ?_⟩
  rw [div_self hNpos.ne', mul_one, mul_one] at hpk
  rw [dist_eq_norm]
  refine hpk.trans_lt ?_
  rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε (Real.exp_pos K)]

/-- If a curve in the closed submonoid `S` starts at `1` with velocity `X`, then `exp (t X)` lies
in `S` for every `t ≥ 0`. -/
theorem exp_smul_mem_of_hasDerivWithinAt {S : Submonoid 𝔸} (hS : IsClosed (S : Set 𝔸)) {k : ℝ → 𝔸}
    {X : 𝔸} (h0 : k 0 = 1) (hk : HasDerivWithinAt k X (Icc 0 1) 0)
    (hkS : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ S) {t : ℝ} (ht : 0 ≤ t) : NormedSpace.exp (t • X) ∈ S := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [S.one_mem]
  have hm : Tendsto (fun n : ℕ => t / (n + 1 : ℕ)) atTop (𝓝[Icc 0 1 \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_div_atTop_nhds_zero_nat t).comp
      (tendsto_add_atTop_nat 1), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt t
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : t ≤ (n + 1 : ℕ) := hN.le.trans (by exact_mod_cast hn.trans n.le_succ)
    exact ⟨⟨by positivity, (div_le_one (by positivity)).2 hn'⟩, (div_pos ht (by positivity)).ne'⟩
  have hs := ((hasDerivWithinAt_iff_tendsto_slope.1 hk).comp hm).const_smul t
  have hp : Tendsto (fun n : ℕ => k (t / (n + 1 : ℕ)) ^ (n + 1)) atTop
      (𝓝 (NormedSpace.exp (t • X))) :=
    NormedSpace.tendsto_pow_exp (u := fun n : ℕ => k (t / (n + 1 : ℕ)))
      (tendsto_add_atTop_nat 1) (hs.congr fun n => by
        rw [Function.comp_apply, slope_def_module, h0, sub_zero, smul_smul, inv_div,
          mul_div_cancel₀ _ ht.ne'])
  refine hS.mem_of_tendsto hp ?_
  filter_upwards [hm.eventually self_mem_nhdsWithin] with n hn
  exact S.pow_mem (hkS _ hn.1) _

end FurtherTheory.BoundaryValues
