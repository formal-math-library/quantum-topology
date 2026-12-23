/-
Strong convergence of the rescaled remainders of a uniform asymptotic expansion.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Rescaled remainders of a uniform asymptotic expansion

Let `f n z` have the expansion `∑ k, R k z * (z / n) ^ k` to every order, uniformly in `z` near `0`.
Then the rescaled remainders `(n / z) ^ N * (f n z - ∑ k < N, R k z * (z / n) ^ k)` converge to
`R N`, uniformly on bounded sets.  At `z = 0` they have a removable singularity, with the value
`R N 0` for every `n`.

* `norm_rescaledRemainder_sub_le`: the distance to `R N z`.
* `differentiableOn_update_rescaledRemainder`: the singularity at `0` is removable.
* `tendstoUniformlyOn_update_rescaledRemainder`: uniform convergence.
* `tendstoLocallyUniformlyOn_iteratedDeriv`: iterated derivatives of holomorphic functions converge
  with the functions.
-/

open Filter Topology

namespace FurtherTheorems.ColouredJonesAsymptotics

variable {U S : Set ℂ} {f R : ℕ → ℂ → ℂ} {N n : ℕ} {C : ℝ} {z : ℂ}

/-- If the expansion of `f n z` up to order `N` has an error of order `N + 1` in `z / n`, then the
rescaled remainder of order `N` differs from `R N z` by at most a multiple of `z / n`. -/
theorem norm_rescaledRemainder_sub_le (hn : 1 ≤ n) (hz : z ≠ 0)
    (h : ‖f n z - ∑ k ∈ Finset.range (N + 1), R k z * (z / n) ^ k‖ ≤ C * (‖z‖ / n) ^ (N + 1)) :
    ‖(n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k) - R N z‖ ≤
      C * (‖z‖ / n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ((n : ℂ) / z) ^ N * (z / n) ^ N = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm (n : ℂ) z, div_self (mul_ne_zero hz hn0), one_pow]
  have h2 : ((n : ℝ) / ‖z‖) ^ N * (‖z‖ / n) ^ N = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), one_pow]
  have key : (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k) - R N z =
      (n / z) ^ N * (f n z - ∑ k ∈ Finset.range (N + 1), R k z * (z / n) ^ k) := by
    rw [Finset.sum_range_succ]
    linear_combination R N z * h1
  rw [key, norm_mul, norm_pow, norm_div, Complex.norm_natCast]
  calc (n / ‖z‖) ^ N * ‖f n z - ∑ k ∈ Finset.range (N + 1), R k z * (z / n) ^ k‖
      ≤ (n / ‖z‖) ^ N * (C * (‖z‖ / n) ^ (N + 1)) := by gcongr
    _ = C * (‖z‖ / n) := by linear_combination C * (‖z‖ / n) * h2

/-- The rescaled remainder of order `N`, with the value `R N 0` at `0`, is holomorphic. -/
theorem differentiableOn_update_rescaledRemainder (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hn : 1 ≤ n)
    (hf : DifferentiableOn ℂ (f n) U) (hR : ∀ k, DifferentiableOn ℂ (R k) U)
    (h : ∀ z ∈ U,
      ‖f n z - ∑ k ∈ Finset.range (N + 1), R k z * (z / n) ^ k‖ ≤ C * (‖z‖ / n) ^ (N + 1)) :
    DifferentiableOn ℂ (Function.update
      (fun z => (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k)) 0 (R N 0))
      U := by
  have hU0 : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds h0
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU0]
  refine ⟨?_, ?_⟩
  · have hd : DifferentiableOn ℂ
        (fun z => (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k)) (U \ {0}) := by
      refine DifferentiableOn.mul ?_ ((hf.mono Set.sdiff_subset).sub ?_)
      · exact ((differentiableOn_const _).div differentiableOn_id fun z hz => hz.2).pow N
      · refine DifferentiableOn.fun_sum fun k _ => ?_
        exact ((hR k).mono Set.sdiff_subset).mul ((differentiableOn_id.div_const _).pow k)
    exact hd.congr fun z hz => Function.update_of_ne hz.2 _ _
  · rw [continuousAt_update_same]
    have hRN : Tendsto (R N) (𝓝[≠] 0) (𝓝 (R N 0)) :=
      ((hR N).continuousOn.continuousAt hU0).tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto
        (fun z => (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k) - R N z)
        (𝓝[≠] 0) (𝓝 0) := by
      have hb : Tendsto (fun z : ℂ => C * (‖z‖ / n)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous fun z : ℂ => C * (‖z‖ / n) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU0] with z hz hzU
      exact norm_rescaledRemainder_sub_le hn hz (h z hzU)
    simpa using hsub.add hRN

/-- The rescaled remainders of order `N`, with the value `R N 0` at `0`, converge to `R N`
uniformly on bounded sets. -/
theorem tendstoUniformlyOn_update_rescaledRemainder
    (h : ∀ z ∈ U, ∀ n : ℕ, 1 ≤ n →
      ‖f n z - ∑ k ∈ Finset.range (N + 1), R k z * (z / n) ^ k‖ ≤ C * (‖z‖ / n) ^ (N + 1))
    (hSU : S ⊆ U) (hS : Bornology.IsBounded S) :
    TendstoUniformlyOn
      (fun (n : ℕ) => Function.update
        (fun z => (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k)) 0 (R N 0))
      (R N) atTop S := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall 0
  have hlim : Tendsto (fun n : ℕ => |C| * |r| / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn hn1 z hz
  obtain rfl | hz0 := eq_or_ne z 0
  · simpa using hε
  rw [Function.update_of_ne hz0, dist_comm, dist_eq_norm]
  have hzr : ‖z‖ ≤ |r| := (mem_closedBall_zero_iff.mp (hr hz)).trans (le_abs_self r)
  refine (norm_rescaledRemainder_sub_le hn1 hz0 (h z (hSU hz) n hn1)).trans_lt
    (lt_of_le_of_lt ?_ hn)
  rw [mul_div_assoc]
  gcongr
  exact le_abs_self C

/-- If holomorphic functions converge locally uniformly on an open set, then so do their iterated
derivatives. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hU : IsOpen U)
    (h : TendstoLocallyUniformlyOn g G atTop U) (hg : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) U)
    (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (g n)) (iteratedDeriv j G) atTop U := by
  suffices H : TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (g n)) (iteratedDeriv j G)
      atTop U ∧ ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv j (g n)) U from H.1
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨h, hg⟩
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.deriv ih.2 hU, ih.2.mono fun n hn => hn.deriv hU⟩

end FurtherTheorems.ColouredJonesAsymptotics
