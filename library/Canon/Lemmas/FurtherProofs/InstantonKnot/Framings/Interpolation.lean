/-
Maps that are bounded in two orders of a scale are bounded between.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolation in the scale of an operator

A linear map which is bounded in the orders `0` and `k` of the scale of a solvable operator is
bounded in the orders between, with the same constant.  For finite sums of eigenvectors this is
Hadamard's theorem on three lines.

## Main results

* `FurtherProofs.InstantonKnot.sum_sq_le_of_le`: matrices.
* `FurtherProofs.InstantonKnot.norm_embed_le_of_le`: linear maps.
-/

open Module UniformSpace Complex.HadamardThreeLines Filter Topology
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

section Matrix

variable {F G : Type*} [Fintype F] [Fintype G] {M : G → F → ℝ}

/-- Bounds of a real matrix hold for complex vectors. -/
private theorem sum_norm_sq_le {x : G → ℝ} {y : F → ℝ} {C : ℝ}
    (h : ∀ a : F → ℝ, ∑ i, (x i * ∑ j, M i j * a j) ^ 2 ≤ C * ∑ j, (y j * a j) ^ 2) (w : F → ℂ) :
    ∑ i, (x i * ‖∑ j, M i j * w j‖) ^ 2 ≤ C * ∑ j, (y j * ‖w j‖) ^ 2 := by
  have h1 (r : ℝ) (z : ℂ) : (r * ‖z‖) ^ 2 = (r * z.re) ^ 2 + (r * z.im) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [h1, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

/-- **Interpolation for matrices.** A matrix which is bounded for the weights `μ ^ 0` and `μ ^ k`
is bounded for the weights between. -/
theorem sum_sq_le_of_le {μ : F → ℝ} {ν : G → ℝ} (hμ : ∀ j, 0 < μ j) (hν : ∀ i, 0 < ν i) {C : ℝ}
    {n k : ℕ} (hnk : n ≤ k)
    (h0 : ∀ a : F → ℝ, ∑ i, (∑ j, M i j * a j) ^ 2 ≤ C ^ 2 * ∑ j, a j ^ 2)
    (hk : ∀ a : F → ℝ, ∑ i, (ν i ^ k * ∑ j, M i j * a j) ^ 2 ≤ C ^ 2 * ∑ j, (μ j ^ k * a j) ^ 2)
    (a : F → ℝ) :
    ∑ i, (ν i ^ n * ∑ j, M i j * a j) ^ 2 ≤ C ^ 2 * ∑ j, (μ j ^ n * a j) ^ 2 := by
  obtain rfl | hk0 := Nat.eq_zero_or_pos k
  · simpa [Nat.le_zero.1 hnk] using h0 a
  set N := |C| * √(∑ j, (μ j ^ n * a j) ^ 2) with hN
  let f (z : ℂ) : EuclideanSpace ℂ G := WithLp.toLp 2 fun i =>
    (ν i : ℂ) ^ z * ∑ j, M i j * ((μ j : ℂ) ^ (-z) * (μ j ^ n * a j : ℝ))
  have hf (z : ℂ) : ‖f z‖ ^ 2 = ∑ i, ‖(ν i : ℂ) ^ z * ∑ j, M i j *
      ((μ j : ℂ) ^ (-z) * (μ j ^ n * a j : ℝ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have hμ' (j) : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ j).ne'
  have hν' (i) : (ν i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hν i).ne'
  have hd : Differentiable ℂ f := differentiable_euclidean.2 fun i =>
    (differentiable_id.const_cpow (.inl (hν' i))).mul <| Differentiable.fun_sum fun j _ =>
      ((differentiable_id.neg.const_cpow (.inl (hμ' j))).mul_const _).const_mul _
  have hN0 : 0 ≤ N := by positivity
  have hN2 : N ^ 2 = C ^ 2 * ∑ j, (μ j ^ n * a j) ^ 2 := by
    rw [hN, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hline {z : ℂ} (h : ∀ w : F → ℂ, (∀ j, ‖w j‖ = μ j ^ (-z.re) * |μ j ^ n * a j|) →
      ∑ i, (ν i ^ z.re * ‖∑ j, M i j * w j‖) ^ 2 ≤ N ^ 2) : ‖f z‖ ≤ N := by
    refine abs_le_of_sq_le_sq' ?_ hN0 |>.2
    rw [hf]
    refine le_trans (le_of_eq ?_) (h (fun j => (μ j : ℂ) ^ (-z) * (μ j ^ n * a j : ℝ)) fun j => ?_)
    · simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hν _)]
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hμ _), Complex.norm_real, Complex.neg_re,
        Real.norm_eq_abs]
  have key : ‖f n‖ ≤ N ^ (1 - ((n : ℂ).re - 0) / (k - 0)) * N ^ (((n : ℂ).re - 0) / (k - 0)) := by
    refine norm_le_interp_of_mem_verticalClosedStrip' (Nat.cast_pos.2 hk0) ?_ hd.diffContOnCl
      ?_ ?_ ?_
    · simpa [verticalClosedStrip] using hnk
    · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) k)
        (f := fun r : ℝ => ∑ i, ∑ j, ν i ^ r * (|M i j| * (μ j ^ (-r) * |μ j ^ n * a j|)))
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (Real.continuous_const_rpow (hν i).ne').mul (continuous_const.mul
            (((Real.continuous_const_rpow (hμ j).ne').comp continuous_neg).mul
              continuous_const))).continuousOn
      refine ⟨B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine le_trans ?_ ((le_abs_self _).trans (hB z.re hz))
      refine (abs_le_of_sq_le_sq' ((hf z).trans_le (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
        norm_nonneg _)) (Finset.sum_nonneg fun i _ => norm_nonneg _)).2.trans
          (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hν _),
        Complex.norm_cpow_eq_rpow_re_of_pos (hμ _), Complex.norm_real, Complex.neg_re,
        Real.norm_eq_abs, abs_mul]
    · rintro z (hz : z.re = 0)
      refine hline fun w hw => ?_
      simp only [hz, neg_zero, Real.rpow_zero, one_mul] at hw
      simpa only [hz, hw, hN2, Real.rpow_zero, Pi.one_apply, one_mul, sq_abs] using
        sum_norm_sq_le (x := 1) (y := 1) (by simpa using h0) w
    · rintro z (hz : z.re = k)
      refine hline fun w hw => ?_
      simp only [hz, Real.rpow_natCast, Real.rpow_neg (hμ _).le] at hw ⊢
      refine (sum_norm_sq_le hk w).trans_eq ?_
      simp only [hw, hN2]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_inv_cancel_left₀ (pow_pos (hμ j) k).ne', sq_abs]
  have h1 : N ^ (1 - ((n : ℂ).re - 0) / (k - 0)) * N ^ (((n : ℂ).re - 0) / (k - 0)) = N := by
    rw [← Real.rpow_add_of_nonneg hN0, sub_add_cancel, Real.rpow_one]
    · rw [sub_nonneg]
      refine div_le_one_of_le₀ ?_ (by simp)
      simpa using hnk
    · simp only [Complex.natCast_re, sub_zero]
      positivity
  rw [h1] at key
  have h2 := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [hf, hN2] at h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h2
  have h3 : ∑ j, M i j * ((μ j : ℂ) ^ (-(n : ℂ)) * (μ j ^ n * a j : ℝ)) =
      (∑ j, M i j * a j : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.cpow_neg, Complex.cpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero n (hμ' j))]
  rw [h3, Complex.cpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

end Matrix

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- **Interpolation.** A linear map which is bounded in the orders `0` and `k` is bounded in the
orders between. -/
theorem norm_embed_le_of_le {n k : ℕ} (hnk : n ≤ k) {K : End ℝ S} {C : ℝ}
    (h0 : ∀ u, ‖K u‖ ≤ C * ‖u‖) (hk : ∀ u, ‖hT.embed k (K u)‖ ≤ C * ‖hT.embed k u‖) (u : S) :
    ‖hT.embed n (K u)‖ ≤ C * ‖hT.embed n u‖ := by
  classical
  obtain rfl | hu := eq_or_ne u 0
  · simp
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h0 u)) (norm_pos_iff.2 hu)
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  set μ : ι → ℝ := fun i => |lam i - hT.shiftConst| with hμ
  have hev (m i) : (hT.shiftEquiv ^ m) (ev i) = (lam i - hT.shiftConst) ^ m • ev i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, SolvableOperator.shiftEquiv_apply, heig,
        ← sub_smul, smul_smul, pow_succ]
  have hemb (m i) (v : S) :
      ⟪b i, hT.embed m v⟫ = (lam i - hT.shiftConst) ^ m * ⟪b i, (v : Completion S)⟫ := by
    rw [← hb, SolvableOperator.embed_apply, Completion.inner_coe, ← hT.inner_shiftEquiv_pow, hev,
      real_inner_smul_left, Completion.inner_coe]
  have hμ0 (i) : 0 < μ i := by
    refine abs_pos.2 fun h => b.orthonormal.ne_zero i ?_
    have h1 := hev 1 i
    rw [h, pow_one, pow_one, zero_smul, map_eq_zero_iff _ hT.shiftEquiv.injective] at h1
    rw [← hb, h1, Completion.coe_zero]
  have hsum (F : Finset ι) (m) (a : F → ℝ) :
      ‖hT.embed m (∑ j : F, a j • ev j)‖ ^ 2 = ∑ j : F, (μ j ^ m * a j) ^ 2 := by
    have h1 : hT.embed m (∑ j : F, a j • ev j) =
        ∑ j : F, ((lam j - hT.shiftConst) ^ m * a j) • b j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, SolvableOperator.embed_apply, hev, Completion.coe_smul, hb, smul_smul, mul_comm]
    rw [h1, ← real_inner_self_eq_norm_sq]
    refine ((b.orthonormal.comp _ Subtype.val_injective).inner_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [conj_trivial, ← sq, mul_pow, mul_pow, hμ, ← abs_pow, sq_abs]
  have hle (G : Finset ι) (m) (v : S) :
      ∑ i : G, (μ i ^ m * ⟪b i, (v : Completion S)⟫) ^ 2 ≤ ‖hT.embed m v‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (b.orthonormal.sum_inner_products_le (hT.embed m v) (s := G))
    rw [← Finset.sum_coe_sort G]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hemb, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, hμ, ← abs_pow, sq_abs]
  -- finite sums of eigenvectors
  have key (F G : Finset ι) (a : F → ℝ) :
      ∑ i : G, (μ i ^ n * ⟪b i, (K (∑ j : F, a j • ev j) : Completion S)⟫) ^ 2 ≤
        C ^ 2 * ∑ j : F, (μ j ^ n * a j) ^ 2 := by
    have h1 (i : ι) (a : F → ℝ) : ∑ j : F, ⟪b i, (K (ev j) : Completion S)⟫ * a j =
        ⟪b i, (K (∑ j : F, a j • ev j) : Completion S)⟫ := by
      rw [map_sum, ← toCompletion_apply, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, real_inner_smul_right, mul_comm, toCompletion_apply]
    have h2 := sum_sq_le_of_le (F := F) (G := G) (μ := fun j => μ j) (ν := fun i => μ i) (C := C)
      (M := fun i j => ⟪b i, (K (ev j) : Completion S)⟫) (fun j => hμ0 j) (fun i => hμ0 i) hnk
      (fun a => ?_) (fun a => ?_) a
    · simpa only [h1] using h2
    · have h3 := hle G 0 (K (∑ j : F, a j • ev j))
      have h4 := hsum F 0 a
      simp only [pow_zero, one_mul, SolvableOperator.embed_zero, Completion.norm_coe] at h3 h4
      simp only [h1]
      refine h3.trans ?_
      rw [← h4, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h0 _) 2
    · simp only [h1]
      refine (hle G k _).trans ?_
      rw [← hsum, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hk _) 2
  have hK (x : S) : ‖(K x : Completion S)‖ ≤ C * ‖(x : Completion S)‖ := by
    simpa only [Completion.norm_coe] using h0 x
  -- they are dense
  let p (F : Finset ι) : S := ∑ j : F, ⟪b j, (u : Completion S)⟫ • ev j
  have hp : Tendsto (fun F => (p F : Completion S)) atTop (𝓝 u) := by
    refine (b.hasSum_repr (u : Completion S)).congr fun F => ?_
    have h1 : (p F : Completion S) = ∑ j : F, ⟪b j, (u : Completion S)⟫ • b j := by
      refine (map_sum toCompletion _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul, toCompletion_apply, hb]
    rw [h1, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun j _ => by rw [b.repr_apply_apply]
  have hKp : Tendsto (fun F => (K (p F) : Completion S)) atTop (𝓝 (K u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun F => norm_nonneg _) (fun F => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hp).const_mul C))
    rw [← Completion.coe_sub, ← Completion.coe_sub, ← map_sub]
    exact hK _
  have h1 (G : Finset ι) : ∑ i : G, (μ i ^ n * ⟪b i, (K u : Completion S)⟫) ^ 2 ≤
      C ^ 2 * ‖hT.embed n u‖ ^ 2 := by
    refine le_of_tendsto' (tendsto_finsetSum _ fun i _ =>
      ((tendsto_const_nhds.inner hKp).const_mul _).pow 2) fun F => ?_
    exact (key F G _).trans (mul_le_mul_of_nonneg_left (hle F n u) (sq_nonneg C))
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hC (norm_nonneg _)) |>.2
  rw [mul_pow, ← real_inner_self_eq_norm_sq]
  refine hasSum_le_of_sum_le (b.hasSum_inner_mul_inner _ _) fun G => (le_of_eq ?_).trans (h1 G)
  rw [← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, ← sq, hemb, mul_pow, mul_pow, hμ, ← abs_pow, sq_abs]

end FurtherProofs.InstantonKnot
