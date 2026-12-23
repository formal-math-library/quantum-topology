/-
A class function on a unitary group with its only maximum at the identity.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A peaked class function

The function `peak U = |1 + tr U| ^ 2 / (n + 1) ^ 2` on unitary matrices of size `n` is at most
`1`, with equality at the identity alone.  At `exp X` with `X` skew-Hermitian of trace zero it is
`1 + tr (X ^ 2) / (n + 1) + o (|X| ^ 2)`.

## Main results

* `FurtherProofs.VerlindeVolume.peak_le_one`
* `FurtherProofs.VerlindeVolume.eq_one_of_peak_eq_one`
* `FurtherProofs.VerlindeVolume.peak_exp_isLittleO`
-/

open Matrix Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The function `|1 + tr U| ^ 2 / (n + 1) ^ 2`. -/
def peak (U : Matrix n n ℂ) : ℝ :=
  Complex.normSq (1 + U.trace) / ((Fintype.card n : ℝ) + 1) ^ 2

omit [DecidableEq n] in
/-- It is continuous. -/
theorem continuous_peak : Continuous (peak : Matrix n n ℂ → ℝ) :=
  (Complex.continuous_normSq.comp (continuous_const.add continuous_id.matrix_trace)).div_const _

omit [DecidableEq n] in
/-- It is not negative. -/
theorem peak_nonneg (U : Matrix n n ℂ) : 0 ≤ peak U :=
  div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

/-- The trace of a unitary matrix is at most its size in norm. -/
theorem norm_trace_le {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U.trace‖ ≤ Fintype.card n := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i).trans ?_)
  simp

/-- It is at most `1` on unitary matrices. -/
theorem peak_le_one {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : peak U ≤ 1 := by
  have h1 : ‖1 + U.trace‖ ≤ (Fintype.card n : ℝ) + 1 :=
    (norm_add_le _ _).trans (by rw [norm_one, add_comm]; gcongr; exact norm_trace_le hU)
  rw [peak, div_le_one (by positivity), Complex.normSq_eq_norm_sq]
  gcongr

/-- It is `1` only at the identity. -/
theorem eq_one_of_peak_eq_one {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (h : peak U = 1) :
    U = 1 := by
  have hN : (0 : ℝ) < (Fintype.card n : ℝ) + 1 := by positivity
  rw [peak, div_eq_one_iff_eq (by positivity), Complex.normSq_apply] at h
  have h1 := norm_trace_le hU
  have h2 : U.trace.re ^ 2 + U.trace.im ^ 2 ≤ (Fintype.card n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have h3 : (Fintype.card n : ℝ) ≤ U.trace.re := by
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
    nlinarith
  -- the squared distance to the identity
  have h4 : ((1 - U) * (1 - U)ᴴ).trace = 2 * (Fintype.card n : ℂ) - U.trace - star U.trace := by
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, hUU, one_mul, one_mul,
      mul_one, trace_sub, trace_sub, trace_sub, trace_one, trace_conjTranspose]
    ring
  have hN0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hre : U.trace.re = Fintype.card n := le_antisymm (by nlinarith [sq_nonneg U.trace.im]) h3
  have him : U.trace.im = 0 := by
    rw [hre] at h2
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have htr : U.trace = Fintype.card n := Complex.ext (by simp [hre]) (by simp [him])
  have h5 : ((1 - U) * (1 - U)ᴴ).trace = 0 := by
    rw [h4, htr]
    simp
    ring
  have h6 := trace_mul_conjTranspose_self_eq_zero_iff.1 h5
  exact (sub_eq_zero.1 h6).symm

/-- The exponential to third order. -/
theorem exp_sub_isBigO : (fun X : Matrix n n ℂ =>
    NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)) =O[𝓝 0] fun X => ‖X‖ ^ 3 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix n n ℂ)).isBigO_sub_partialSum_pow 3
  refine h.congr_left fun X => ?_
  rw [zero_add, FormalMultilinearSeries.partialSum]
  simp [Finset.sum_range_succ, NormedSpace.expSeries_apply_eq]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The expansion at the identity.** -/
theorem peak_exp_isLittleO (X : V →L[ℝ] Matrix n n ℂ) (hskew : ∀ w, (X w)ᴴ = -X w)
    (htr : ∀ w, (X w).trace = 0) :
    (fun w => peak (NormedSpace.exp (X w)) -
      (1 - -(X w ^ 2).trace.re / ((Fintype.card n : ℝ) + 1))) =o[𝓝 0] fun w => ‖w‖ ^ 2 := by
  set N : ℝ := (Fintype.card n : ℝ) + 1 with hNdef
  have hN : 0 < N := by positivity
  let t : V → ℂ := fun w => (X w ^ 2).trace
  let R : V → Matrix n n ℂ := fun w =>
    NormedSpace.exp (X w) - (1 + X w + (1 / 2 : ℂ) • X w ^ 2)
  let u : V → ℂ := fun w => (R w).trace
  have ht : ∀ w, (t w).im = 0 := fun w => by
    have h : star (t w) = t w := by
      rw [← trace_conjTranspose, conjTranspose_pow, hskew, neg_sq]
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  have hX0 : Tendsto X (𝓝 0) (𝓝 0) := by simpa using X.continuous.tendsto 0
  have hR : R =O[𝓝 0] fun w => ‖w‖ ^ 3 :=
    (exp_sub_isBigO.comp_tendsto hX0).trans ((X.isBigO_id _).norm_norm.pow 3)
  let T : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (traceLinearMap n ℂ ℂ)
  have hu : u =O[𝓝 0] fun w => ‖w‖ ^ 3 := (T.isBigO_comp R _).trans hR
  have ht2 : t =O[𝓝 0] fun w => ‖w‖ ^ 2 := by
    exact (T.isBigO_comp (fun w => X w ^ 2) _).trans ((X.isBigO_id (𝓝 0)).norm_right.pow 2)
  have hw : Tendsto (fun w : V => ‖w‖) (𝓝 0) (𝓝 0) := by simpa using tendsto_norm_zero (E := V)
  have hpow : ∀ {a b : ℕ}, a < b → (fun w : V => ‖w‖ ^ b) =o[𝓝 0] fun w => ‖w‖ ^ a := fun h =>
    (isLittleO_pow_pow h).comp_tendsto hw
  have hure : (fun w => (u w).re) =O[𝓝 0] fun w => ‖w‖ ^ 3 :=
    (isBigO_of_le _ fun w => by simpa using Complex.abs_re_le_norm (u w)).trans hu
  have htre : (fun w => (t w).re) =O[𝓝 0] fun w => ‖w‖ ^ 2 :=
    (isBigO_of_le _ fun w => by simpa using Complex.abs_re_le_norm (t w)).trans ht2
  have hkey : ∀ w, peak (NormedSpace.exp (X w)) - (1 - -(t w).re / N) =
      (N ^ 2)⁻¹ * ((t w).re ^ 2 / 4 + 2 * N * (u w).re + (t w).re * (u w).re +
        Complex.normSq (u w)) := by
    intro w
    have hz : 1 + (NormedSpace.exp (X w)).trace = (N : ℂ) + t w / 2 + u w := by
      have : NormedSpace.exp (X w) = 1 + X w + (1 / 2 : ℂ) • X w ^ 2 + R w := by simp [R]
      rw [this, trace_add, trace_add, trace_add, trace_one, htr, trace_smul, hNdef]
      push_cast
      simp only [t, u, smul_eq_mul]
      ring
    rw [peak, hz, Complex.normSq_apply, Complex.normSq_apply]
    have h1 : ((N : ℂ) + t w / 2 + u w).re = N + (t w).re / 2 + (u w).re := by simp
    have h2 : ((N : ℂ) + t w / 2 + u w).im = (u w).im := by simp [ht]
    rw [h1, h2]
    field_simp
    ring
  refine IsLittleO.congr_left ?_ fun w => (hkey w).symm
  refine IsLittleO.const_mul_left ?_ _
  refine ((IsLittleO.add ?_ ?_).add ?_).add ?_
  · have := (htre.pow 2).trans_isLittleO
      ((hpow (show 2 < 4 by norm_num)).congr_left fun w => (pow_mul ‖w‖ 2 2))
    simpa [div_eq_inv_mul] using this.const_mul_left 4⁻¹
  · exact (hure.trans_isLittleO (hpow (by norm_num))).const_mul_left _
  · refine (htre.mul hure).trans_isLittleO ?_
    exact (hpow (show 2 < 5 by norm_num)).congr_left fun w => by ring
  · have : (fun w => Complex.normSq (u w)) =O[𝓝 0] fun w => (‖w‖ ^ 3) ^ 2 := by
      refine ((hu.norm_left.pow 2)).congr_left fun w => (Complex.normSq_eq_norm_sq _).symm
    refine this.trans_isLittleO ((hpow (show 2 < 6 by norm_num)).congr_left fun w => by ring)

end FurtherProofs.VerlindeVolume
