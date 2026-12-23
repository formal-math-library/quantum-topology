/-
Convex combinations of the tails of a bounded sequence which converge.
-/
import Canon.Lemmas.SeibergWitten.Compactness.MeanConvergence
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Convergent averages of tails

A bounded sequence in a Hilbert space need not have a convergent subsequence, but there are convex
combinations of its members from `n` on which converge as `n` tends to infinity.  A sequence which
converges in the mean is not affected by such combinations.

## Main definition

* `FurtherProofs.PropertyP.IsTailWeight n w`: the weights `w` of a convex combination of the
  members from `n` on.

## Main results

* `FurtherProofs.PropertyP.exists_isTailWeight_tendsto`: the convergent combinations.
* `FurtherProofs.PropertyP.exists_tailSum_convergesInMean`: the same for functions.
* `FurtherProofs.PropertyP.convergesInMean_tailSum`: combinations of a convergent sequence.
-/

open Filter Topology MeasureTheory Manifold
open scoped ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- The weights of a convex combination of indices from `n` on. -/
structure IsTailWeight (n : ℕ) (w : ℕ →₀ ℝ) : Prop where
  nonneg (k : ℕ) : 0 ≤ w k
  eq_zero {k : ℕ} : k < n → w k = 0
  sum_eq_one : w.sum (fun _ a => a) = 1

theorem isTailWeight_single (n : ℕ) : IsTailWeight n (Finsupp.single n 1) where
  nonneg k := by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  eq_zero hk := Finsupp.single_eq_of_ne (by omega)
  sum_eq_one := by simp

theorem IsTailWeight.mono {n m : ℕ} {w : ℕ →₀ ℝ} (h : IsTailWeight m w) (hnm : n ≤ m) :
    IsTailWeight n w :=
  ⟨h.nonneg, fun hk => h.eq_zero (hk.trans_le hnm), h.sum_eq_one⟩

theorem convex_isTailWeight (n : ℕ) : Convex ℝ {w : ℕ →₀ ℝ | IsTailWeight n w} := by
  refine fun w hw v hv a b ha hb hab => ⟨fun k => ?_, fun {k} hk => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hw.nonneg k)) (mul_nonneg hb (hv.nonneg k))
  · simp [hw.eq_zero hk, hv.eq_zero hk]
  · have h : ∀ u : ℕ →₀ ℝ, u.sum (fun _ a => a) =
        Finsupp.linearCombination ℝ (fun _ : ℕ => (1 : ℝ)) u := fun u => by
      simp [Finsupp.linearCombination_apply]
    have hw1 := hw.sum_eq_one
    have hv1 := hv.sum_eq_one
    rw [h] at hw1 hv1 ⊢
    rw [map_add, map_smul, map_smul, hw1, hv1, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- **Convergent convex combinations of the tails of a bounded sequence.** -/
theorem exists_isTailWeight_tendsto {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {b : ℕ → F} {R : ℝ} (hb : ∀ n, ‖b n‖ ≤ R) :
    ∃ (w : ℕ → ℕ →₀ ℝ) (p : F), (∀ n, IsTailWeight n (w n)) ∧
      Tendsto (fun n => (w n).sum fun k a => a • b k) atTop (𝓝 p) := by
  set C : ℕ → Set F := fun n => Finsupp.linearCombination ℝ b '' {w | IsTailWeight n w} with hC
  set K : ℕ → Set F := fun n => closure (C n) with hK
  have hCK : ∀ n, C n ⊆ K n := fun n => subset_closure
  have hconv : ∀ n, Convex ℝ (K n) := fun n =>
    ((convex_isTailWeight n).linear_image (Finsupp.linearCombination ℝ b)).closure
  have hbC : ∀ n, b n ∈ C n := fun n => ⟨_, isTailWeight_single n, by simp⟩
  have hanti : ∀ {n m}, n ≤ m → K m ⊆ K n := fun hnm =>
    closure_mono (Set.image_mono fun w hw => IsTailWeight.mono hw hnm)
  have hmin : ∀ n, ∃ p ∈ K n, ∀ y ∈ K n, ‖p‖ ≤ ‖y‖ := fun n => by
    obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, hCK n (hbC n)⟩
      isClosed_closure.isComplete (hconv n) 0
    refine ⟨p, hp, fun y hy => ?_⟩
    rw [zero_sub, norm_neg] at h
    rw [h]
    exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨y, hy⟩ : K n)).trans_eq
      (by rw [zero_sub, norm_neg])
  choose p hp hpmin using hmin
  have hmono : Monotone fun n => ‖p n‖ ^ 2 := fun n m hnm =>
    pow_le_pow_left₀ (norm_nonneg _) (hpmin n _ (hanti hnm (hp m))) 2
  have hbdd : BddAbove (Set.range fun n => ‖p n‖ ^ 2) := ⟨R ^ 2, Set.forall_mem_range.2 fun n =>
    pow_le_pow_left₀ (norm_nonneg _) ((hpmin n _ (hCK n (hbC n))).trans (hb n)) 2⟩
  set L := ⨆ n, ‖p n‖ ^ 2
  have hL : Tendsto (fun n => ‖p n‖ ^ 2) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hdist : ∀ n m, n ≤ m → ‖p n - p m‖ ^ 2 ≤ 2 * (L - ‖p n‖ ^ 2) := fun n m hnm => by
    have h1 := hpmin n _ (hconv n (hp n) (hanti hnm (hp m)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have h2 := parallelogram_law_with_norm ℝ (p n) (p m)
    have h3 : ‖p m‖ ^ 2 ≤ L := le_ciSup hbdd m
    nlinarith [norm_nonneg (p n)]
  have hcauchy : CauchySeq p := by
    refine cauchySeq_of_le_tendsto_0 (fun n => √(2 * (L - ‖p n‖ ^ 2))) (fun n m N hn hm => ?_) ?_
    · wlog hnm : n ≤ m generalizing n m
      · rw [dist_comm]
        exact this m n hm hn (not_le.1 hnm).le
      rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ((hdist n m hnm).trans ?_)
      linarith [hmono hn]
    · have h := (Real.continuous_sqrt.tendsto _).comp ((hL.const_sub L).const_mul 2)
      rwa [sub_self, mul_zero, Real.sqrt_zero] at h
  obtain ⟨p₀, hp₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hnear : ∀ n : ℕ, ∃ w, IsTailWeight n w ∧
      dist (p n) (Finsupp.linearCombination ℝ b w) < 1 / (n + 1) := fun n => by
    obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hp n) _ Nat.one_div_pos_of_nat
    exact ⟨w, hw, hy⟩
  choose w hw hpw using hnear
  refine ⟨w, p₀, hw, (tendsto_iff_of_dist ?_).1 hp₀⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hpw n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- A sum with the weights of a convex combination is bounded by a bound of the terms. -/
theorem IsTailWeight.sum_mul_le {n : ℕ} {w : ℕ →₀ ℝ} (hw : IsTailWeight n w) {c : ℕ → ℝ≥0∞}
    {C : ℝ≥0∞} (hc : ∀ k, n ≤ k → c k ≤ C) : (∑ k ∈ w.support, ‖w k‖ₑ * c k) ≤ C := by
  have h1 : ∑ k ∈ w.support, ‖w k‖ₑ = 1 := by
    have h2 : ∀ k, ‖w k‖ₑ = ENNReal.ofReal (w k) := fun k =>
      Real.enorm_of_nonneg (hw.nonneg k)
    simp only [h2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw.nonneg k]
    exact (congrArg ENNReal.ofReal hw.sum_eq_one).trans ENNReal.ofReal_one
  calc (∑ k ∈ w.support, ‖w k‖ₑ * c k) ≤ ∑ k ∈ w.support, ‖w k‖ₑ * C := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl (hc k ?_)
        by_contra hkn
        exact Finsupp.mem_support_iff.1 hk (hw.eq_zero (not_le.1 hkn))
    _ = C := by rw [← Finset.sum_mul, h1, one_mul]

variable {X V : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Convex combinations of the tails of a sequence which converges in the mean** converge to the
same limit. -/
theorem convergesInMean_tailSum {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℕ → X → V} {f : X → V}
    (hF : ConvergesInMean p ν F f) {w : ℕ → ℕ →₀ ℝ} (hw : ∀ n, IsTailWeight n (w n)) :
    ConvergesInMean p ν (fun n x => (w n).sum fun k a => a • F k x) f := by
  have hmem : ∀ n, MemLp (fun x => (w n).sum fun k a => a • F k x) p ν := fun n =>
    memLp_finsetSum _ fun k _ => (hF.1 k).const_smul _
  refine ⟨hmem, hF.2.1, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hF.2.2 ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have heq : (fun x => (w n).sum fun k a => a • F k x) - f =
      ∑ k ∈ (w n).support, w n k • (F k - f) := funext fun x => by
    have h1 : f x = (w n).sum fun _ a => a • f x := by
      rw [Finsupp.sum, ← Finset.sum_smul]
      exact (one_smul ℝ (f x)).symm.trans (congrArg (· • f x) (hw n).sum_eq_one.symm)
    rw [Pi.sub_apply, Finset.sum_apply]
    refine (congrArg (_ - ·) h1).trans ?_
    simp only [Finsupp.sum, ← Finset.sum_sub_distrib, Pi.smul_apply, Pi.sub_apply, smul_sub]
  rw [heq]
  refine (eLpNorm_sum_le (fun k _ => ((hF.1 k).1.sub hF.2.1.1).const_smul _) Fact.out).trans ?_
  simp only [eLpNorm_const_smul]
  exact (hw n).sum_mul_le fun k hk => hN k (hn.trans hk)

/-- **Convergent convex combinations of the tails of a sequence bounded in square mean.** -/
theorem exists_tailSum_convergesInMean {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {b : ℕ → X → F} (hb : ∀ n, MemLp (b n) 2 ν) {R : ℝ≥0}
    (hR : ∀ n, eLpNorm (b n) 2 ν ≤ R) :
    ∃ (w : ℕ → ℕ →₀ ℝ) (p : X → F), (∀ n, IsTailWeight n (w n)) ∧
      ConvergesInMean 2 ν (fun n x => (w n).sum fun k a => a • b k x) p := by
  obtain ⟨w, p, hw, hp⟩ := exists_isTailWeight_tendsto (b := fun n => (hb n).toLp (b n))
    (R := R) fun n => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe (hR n)
  refine ⟨w, p, hw, fun n => memLp_finsetSum _ fun k _ => (hb k).const_smul _, Lp.memLp p, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hp).congr fun n => eLpNorm_congr_ae ?_
  have h1 : ∀ᵐ x ∂ν, ∀ k, ((hb k).toLp (b k)) x = b k x :=
    ae_all_iff.2 fun k => (hb k).coeFn_toLp
  have h2 : ∀ᵐ x ∂ν, ∀ k, (w n k • (hb k).toLp (b k)) x = w n k • ((hb k).toLp (b k)) x :=
    ae_all_iff.2 fun k => Lp.coeFn_smul _ _
  filter_upwards [h1, h2, Lp.coeFn_finsetSum (w n).support fun k => w n k • (hb k).toLp (b k)]
    with x hx1 hx2 hx3
  rw [Pi.sub_apply, Pi.sub_apply]
  refine congrArg (· - p x) (hx3.trans ?_)
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (hx2 k).trans (congrArg _ (hx1 k))

end FurtherProofs.PropertyP
