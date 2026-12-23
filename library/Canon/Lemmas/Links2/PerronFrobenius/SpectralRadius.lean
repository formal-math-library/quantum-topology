import Canon.Lemmas.PerronFrobenius.SubInvariant
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# The spectral radius of a non-negative matrix

The spectral radius of a non-negative real matrix is the least upper bound of the growth of positive
vectors: it is at most every subinvariant number, and every larger number is subinvariant.
-/

namespace Published2.PerronFrobenius

open Matrix
open scoped ENNReal NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral radius of the transpose. -/
theorem spectralRadius_transpose (A : Matrix n n ℂ) :
    spectralRadius ℂ Aᵀ = spectralRadius ℂ A := by
  have h (k : ℂ) : k ∈ spectrum ℂ Aᵀ ↔ k ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, Matrix.transpose_sub,
      Matrix.transpose_transpose]
    congr! 4
    simp [Matrix.algebraMap_eq_diagonal]
  simp only [spectralRadius, h]

/-- The spectral radius of a non-negative matrix is at most every subinvariant number. -/
theorem spectralRadius_le_of_subInvariant {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (h : M.SubInvariant r) : spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) ≤ ENNReal.ofReal r := by
  obtain ⟨w, hw, h⟩ := h
  refine iSup₂_le fun k hk => ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hk
  obtain ⟨v, hv, hk⟩ := hk
  have hk (i : n) : k * v i = ∑ j, (M i j : ℂ) * v j := by
    have := congrFun hk i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have : Nonempty n := ⟨j₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖ / w i
  have hpos : 0 < ‖v i‖ / w i :=
    (div_pos (norm_pos_iff.mpr hj₀) (hw j₀)).trans_le (hi j₀)
  have h1 : ‖k‖ * ‖v i‖ ≤ r * ‖v i‖ :=
    calc ‖k‖ * ‖v i‖ = ‖∑ j, (M i j : ℂ) * v j‖ := by rw [← norm_mul, hk]
      _ ≤ ∑ j, M i j * (‖v i‖ / w i * w j) := norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i j)]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw j)).mp (hi j)) (hM i j)
      _ = ‖v i‖ / w i * (M *ᵥ w) i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ‖v i‖ / w i * (r * w i) := mul_le_mul_of_nonneg_left (h i) hpos.le
      _ = r * ‖v i‖ := by field_simp [(hw i).ne']
  have h2 : ‖k‖ ≤ r := le_of_mul_le_mul_right h1 (by
    by_contra h
    exact hpos.ne' (by simp [le_antisymm (not_lt.mp h) (norm_nonneg _)]))
  exact ENNReal.coe_le_coe.mpr (NNReal.le_toNNReal_of_coe_le h2)

/-- The spectral radius of a non-negative matrix is finite. -/
theorem spectralRadius_ne_top {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spectralRadius_le_of_subInvariant hM
    (r := ∑ i, ∑ j, M i j) ⟨1, fun _ => one_pos, fun i => ?_⟩)
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact Finset.single_le_sum (f := fun i => ∑ j, M i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hM i j) (Finset.mem_univ i)

/-- A real eigenvalue is at most the spectral radius. -/
theorem ofReal_le_spectralRadius {M : Matrix n n ℝ} {c : ℝ} {w : n → ℝ} (hw : w ≠ 0)
    (h : M *ᵥ w = c • w) : ENNReal.ofReal c ≤ spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) := by
  have hc : (c : ℂ) ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => w i, fun h0 => hw (funext fun i => by simpa using congrFun h0 i), ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    funext i
    have := congrArg ((↑) : ℝ → ℂ) (congrFun h i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at this
    exact this.symm
  refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ))) =>
    (‖k‖₊ : ℝ≥0∞)) (c : ℂ) hc)
  refine ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ?_)
  rw [coe_nnnorm, Complex.norm_real]
  exact Real.le_norm_self c

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- Every number above the spectral radius of a non-negative matrix is subinvariant. -/
theorem subInvariant_of_spectralRadius_lt {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (h : spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) < ENNReal.ofReal r) : M.SubInvariant r := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  obtain ⟨N, hN, hN0⟩ := ((spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius
    (M.map ((↑) : ℝ → ℂ))).eventually_lt_const h |>.and (Filter.eventually_gt_atTop 0)).exists
  have hpow (k : ℕ) : (M.map ((↑) : ℝ → ℂ)) ^ k = (M ^ k).map ((↑) : ℝ → ℂ) :=
    (Matrix.map_pow M Complex.ofRealHom k).symm
  have hone (k : ℕ) (i : n) : ((M ^ k) *ᵥ 1) i = ∑ j, (M ^ k) i j := by
    simp [Matrix.mulVec, dotProduct]
  have hb (i : n) : ((M ^ N) *ᵥ 1) i ≤ r ^ N := by
    have h1 : (‖(M.map ((↑) : ℝ → ℂ)) ^ N‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ N) := by
      have h2 := ENNReal.rpow_le_rpow hN.le N.cast_nonneg
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN0.ne'), ENNReal.rpow_one,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.le] at h2
    have h3 := ENNReal.coe_le_coe.mp h1
    rw [Matrix.linfty_opNNNorm_def] at h3
    have h4 := (Finset.le_sup (f := fun i => ∑ j, ‖((M.map ((↑) : ℝ → ℂ)) ^ N) i j‖₊)
      (Finset.mem_univ i)).trans h3
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (pow_pos hr N).le, NNReal.coe_sum] at h4
    refine le_trans ?_ h4
    rw [hone]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hpow, Matrix.map_apply, coe_nnnorm, Complex.norm_real]
    exact Real.le_norm_self _
  have hnn (k : ℕ) (i : n) : 0 ≤ ((r ^ k)⁻¹ • (M ^ k) *ᵥ 1) i := by
    rw [Pi.smul_apply, hone, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_pos hr k).le)
      (Finset.sum_nonneg fun j _ => Matrix.pow_apply_nonneg hM k i j)
  refine ⟨∑ k ∈ Finset.range N, (r ^ k)⁻¹ • (M ^ k) *ᵥ 1, fun i => ?_, fun i => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_pos' (fun k _ => hnn k i) ⟨0, Finset.mem_range.mpr hN0, ?_⟩
    simp
  · have h5 : M *ᵥ ∑ k ∈ Finset.range N, (r ^ k)⁻¹ • (M ^ k) *ᵥ 1 =
        r • (∑ k ∈ Finset.range N, (r ^ k)⁻¹ • (M ^ k) *ᵥ (1 : n → ℝ) +
          ((r ^ N)⁻¹ • (M ^ N) *ᵥ 1 - 1)) := by
      have h6 := Finset.sum_range_succ (fun k => (r ^ k)⁻¹ • (M ^ k) *ᵥ (1 : n → ℝ)) N
      rw [Finset.sum_range_succ'] at h6
      simp only [pow_zero, inv_one, one_smul, Matrix.one_mulVec] at h6
      rw [← add_sub_assoc, ← h6, add_sub_cancel_right, Finset.smul_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_smul, pow_succ r,
        _root_.mul_inv_rev, mul_inv_cancel_left₀ hr.ne']
    rw [h5, Pi.smul_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    refine add_le_of_nonpos_right (sub_nonpos.mpr ?_)
    rw [inv_mul_le_one₀ (pow_pos hr N)]
    exact hb i

end Published2.PerronFrobenius
