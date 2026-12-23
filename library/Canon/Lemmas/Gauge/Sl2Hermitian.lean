/-
An `sl₂`-triple in a Lie algebra of matrices closed under the conjugate transpose.
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# `sl₂`-triples in Lie algebras closed under the conjugate transpose

Let `L` be a complex Lie algebra of `n × n` matrices that contains the conjugate transpose `Aᴴ`
of each of its elements `A`, such as the complexified Lie algebra of a group of unitary
matrices.  If `L` contains a matrix that is not normal, it contains an `sl₂`-triple.

The proof is variational.  For `e` in `L` let `K e = e eᴴ - eᴴ e` be its self-commutator; the
ratio `tr (K e K e) / tr (e eᴴ) ^ 2` does not change when `e` is multiplied by a number, so it
attains a greatest value on `L`, at `e₀` say, and the value is positive when some `e` is not
normal.  The derivative of the ratio at `e₀` vanishes in every direction of `L`, which gives
`[K e₀, e₀] = c e₀` with `c = tr (K e₀ K e₀) / tr (e₀ e₀ᴴ) > 0`.  Then `(2 / c) K e₀`,
`√(2 / c) e₀` and `√(2 / c) e₀ᴴ` form an `sl₂`-triple.

## Main results

* `Gauge.smul_selfCommutator_mul_sub_eq`: the equation of a greatest ratio.
* `Gauge.exists_isSl2Triple_of_conjTranspose_mem`: the `sl₂`-triple.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n : Type*} [Fintype n]

/-- The real part of the trace, a continuous real linear functional on complex matrices. -/
def reTraceCLM : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ))

/-- The value of `reTraceCLM` on a matrix `A` is the real part of the trace of `A`. -/
theorem reTraceCLM_apply (A : Matrix n n ℂ) : reTraceCLM A = A.trace.re := rfl

/-- The real part of the trace does not change under the conjugate transpose. -/
theorem reTraceCLM_conjTranspose (A : Matrix n n ℂ) : reTraceCLM Aᴴ = reTraceCLM A := by
  rw [reTraceCLM_apply, reTraceCLM_apply, trace_conjTranspose]
  simp

/-- The real part of the trace of a product does not depend on the order of the factors. -/
theorem reTraceCLM_mul_comm (A B : Matrix n n ℂ) : reTraceCLM (A * B) = reTraceCLM (B * A) := by
  rw [reTraceCLM_apply, reTraceCLM_apply, trace_mul_comm]

/-- The trace of `W Wᴴ` is the sum of the squares of the absolute values of the entries of
`W`, the square length of `W`. -/
theorem reTraceCLM_mul_conjTranspose_self (W : Matrix n n ℂ) :
    reTraceCLM (W * Wᴴ) = ∑ i, ∑ j, Complex.normSq (W i j) := by
  rw [reTraceCLM_apply, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The square length of a matrix is not negative. -/
theorem reTraceCLM_mul_conjTranspose_self_nonneg (W : Matrix n n ℂ) :
    0 ≤ reTraceCLM (W * Wᴴ) := by
  rw [reTraceCLM_mul_conjTranspose_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- The square length of a matrix vanishes only for the zero matrix. -/
theorem reTraceCLM_mul_conjTranspose_self_eq_zero_iff (W : Matrix n n ℂ) :
    reTraceCLM (W * Wᴴ) = 0 ↔ W = 0 := by
  constructor
  · intro h
    rw [reTraceCLM_mul_conjTranspose_self] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (W i j)).mp h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (W i j)).mp
      (h0 i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (h1 j (Finset.mem_univ j))
  · rintro rfl
    simp

/-- The square length of a nonzero matrix is positive. -/
theorem reTraceCLM_mul_conjTranspose_self_pos {W : Matrix n n ℂ} (hW : W ≠ 0) :
    0 < reTraceCLM (W * Wᴴ) :=
  lt_of_le_of_ne (reTraceCLM_mul_conjTranspose_self_nonneg W)
    fun h => hW ((reTraceCLM_mul_conjTranspose_self_eq_zero_iff W).mp h.symm)

/-- The self-commutator `e eᴴ - eᴴ e` of a matrix `e`; it vanishes exactly when `e` is
normal. -/
def selfCommutator (e : Matrix n n ℂ) : Matrix n n ℂ := e * eᴴ - eᴴ * e

/-- The self-commutator of a matrix is Hermitian. -/
theorem conjTranspose_selfCommutator (e : Matrix n n ℂ) :
    (selfCommutator e)ᴴ = selfCommutator e := by
  simp [selfCommutator, conjTranspose_sub, conjTranspose_mul]

/-- The self-commutator is homogeneous of degree two under real multiples. -/
theorem selfCommutator_smul (c : ℝ) (e : Matrix n n ℂ) :
    selfCommutator (c • e) = (c ^ 2) • selfCommutator e := by
  simp only [selfCommutator, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← smul_sub]
  rw [← pow_two]

/-- The self-commutator of the zero matrix is zero. -/
theorem selfCommutator_zero : selfCommutator (0 : Matrix n n ℂ) = 0 := by
  simp [selfCommutator]

/-- The self-commutator `e ↦ e * eᴴ - eᴴ * e` is a continuous map of complex matrices. -/
theorem continuous_selfCommutator :
    Continuous (selfCommutator : Matrix n n ℂ → Matrix n n ℂ) := by
  unfold selfCommutator
  exact (continuous_id.mul continuous_id.matrix_conjTranspose).sub
    (continuous_id.matrix_conjTranspose.mul continuous_id)

variable [DecidableEq n]

/-- On a nonzero complex subspace `L` of matrices the ratio of the square length of the
self-commutator `e eᴴ - eᴴ e` to the square of the square length of `e` attains its greatest
value. -/
theorem exists_forall_selfCommutator_le (L : Submodule ℂ (Matrix n n ℂ)) {A : Matrix n n ℂ}
    (hA : A ∈ L) (hA0 : A ≠ 0) :
    ∃ e₀ ∈ L, e₀ ≠ 0 ∧ ∀ e ∈ L,
      reTraceCLM (selfCommutator e * selfCommutator e) * reTraceCLM (e₀ * e₀ᴴ) ^ 2 ≤
        reTraceCLM (selfCommutator e₀ * selfCommutator e₀) * reTraceCLM (e * eᴴ) ^ 2 := by
  have hcl : IsClosed (L : Set (Matrix n n ℂ)) := L.closed_of_finiteDimensional
  have hcpt : IsCompact ((L : Set (Matrix n n ℂ)) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left hcl
  have hmem : ∀ e ∈ L, e ≠ 0 → (‖e‖⁻¹ : ℝ) • e ∈ (L : Set (Matrix n n ℂ)) ∩ Metric.sphere 0 1 :=
    fun e he he0 => ⟨L.smul_of_tower_mem _ he, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr he0)]⟩
  have hpos : ∀ e ∈ (L : Set (Matrix n n ℂ)) ∩ Metric.sphere 0 1, 0 < reTraceCLM (e * eᴴ) :=
    fun e he => reTraceCLM_mul_conjTranspose_self_pos (by
      rintro rfl
      simpa using he.2)
  have hcont : ContinuousOn (fun e : Matrix n n ℂ =>
      reTraceCLM (selfCommutator e * selfCommutator e) / reTraceCLM (e * eᴴ) ^ 2)
      ((L : Set (Matrix n n ℂ)) ∩ Metric.sphere 0 1) := by
    refine ContinuousOn.div ?_ ?_ fun e he => (pow_pos (hpos e he) 2).ne'
    · exact (reTraceCLM.continuous.comp
        (continuous_selfCommutator.mul continuous_selfCommutator)).continuousOn
    · exact ((reTraceCLM.continuous.comp
        (continuous_id.mul continuous_id.matrix_conjTranspose)).pow 2).continuousOn
  obtain ⟨e₀, he₀, hmax⟩ := hcpt.exists_isMaxOn ⟨_, hmem A hA hA0⟩ hcont
  have he₀0 : e₀ ≠ 0 := by
    rintro rfl
    simpa using he₀.2
  refine ⟨e₀, he₀.1, he₀0, fun e he => ?_⟩
  by_cases he0 : e = 0
  · subst he0
    simp [selfCommutator_zero]
  have hc : (0 : ℝ) < ‖e‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr he0)
  have h1 := isMaxOn_iff.mp hmax _ (hmem e he he0)
  have hN : reTraceCLM (((‖e‖⁻¹ : ℝ) • e) * ((‖e‖⁻¹ : ℝ) • e)ᴴ) =
      (‖e‖⁻¹) ^ 2 * reTraceCLM (e * eᴴ) := by
    rw [conjTranspose_smul, star_trivial, smul_mul_smul_comm, ← pow_two, map_smul, smul_eq_mul]
  have hF : reTraceCLM (selfCommutator ((‖e‖⁻¹ : ℝ) • e) * selfCommutator ((‖e‖⁻¹ : ℝ) • e)) =
      (‖e‖⁻¹) ^ 4 * reTraceCLM (selfCommutator e * selfCommutator e) := by
    rw [selfCommutator_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
    ring
  have hNe : 0 < reTraceCLM (e * eᴴ) := reTraceCLM_mul_conjTranspose_self_pos he0
  have hN₀ : 0 < reTraceCLM (e₀ * e₀ᴴ) := hpos e₀ he₀
  simp only [hN, hF] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : (‖e‖⁻¹) ^ 4 * (reTraceCLM (selfCommutator e * selfCommutator e) *
      reTraceCLM (e₀ * e₀ᴴ) ^ 2) ≤ (‖e‖⁻¹) ^ 4 *
      (reTraceCLM (selfCommutator e₀ * selfCommutator e₀) * reTraceCLM (e * eᴴ) ^ 2) := by
    nlinarith [h1]
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The line `s ↦ e + s x` of matrices has the derivative `x`. -/
theorem hasDerivAt_matrix_add_smul (e x : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => e + s • x) x 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add e

/-- The conjugate transpose of the line `s ↦ e + s x` has the derivative `xᴴ`. -/
theorem hasDerivAt_conjTranspose_matrix_add_smul (e x : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => (e + s • x)ᴴ) xᴴ 0 := by
  have h : (fun s : ℝ => (e + s • x)ᴴ) = fun s : ℝ => eᴴ + s • xᴴ := by
    funext s
    rw [conjTranspose_add, conjTranspose_smul, star_trivial]
  rw [h]
  exact hasDerivAt_matrix_add_smul eᴴ xᴴ

/-- The derivative of the square length of `e + s x` at `s = 0`. -/
theorem hasDerivAt_reTraceCLM_mul_conjTranspose (e x : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => reTraceCLM ((e + s • x) * (e + s • x)ᴴ))
      (2 * reTraceCLM (x * eᴴ)) 0 := by
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) reTraceCLM.hasFDerivAt
    ((hasDerivAt_matrix_add_smul e x).mul (hasDerivAt_conjTranspose_matrix_add_smul e x))
  have h2 : HasDerivAt (fun s : ℝ => reTraceCLM ((e + s • x) * (e + s • x)ᴴ)) _ 0 := h
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero, map_add]
  have h1 : reTraceCLM (e * xᴴ) = reTraceCLM (x * eᴴ) := by
    rw [← reTraceCLM_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h1]
  ring

/-- The derivative of the square length of the self-commutator of `e + s x` at `s = 0`. -/
theorem hasDerivAt_reTraceCLM_selfCommutator (e x : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ =>
        reTraceCLM (selfCommutator (e + s • x) * selfCommutator (e + s • x)))
      (4 * reTraceCLM (x * (eᴴ * selfCommutator e - selfCommutator e * eᴴ))) 0 := by
  have hK : HasDerivAt (fun s : ℝ => selfCommutator (e + s • x))
      (x * eᴴ + e * xᴴ - (xᴴ * e + eᴴ * x)) 0 := by
    have h :=
      ((hasDerivAt_matrix_add_smul e x).mul (hasDerivAt_conjTranspose_matrix_add_smul e x)).sub
        ((hasDerivAt_conjTranspose_matrix_add_smul e x).mul (hasDerivAt_matrix_add_smul e x))
    simp only [zero_smul, add_zero] at h
    exact h
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) reTraceCLM.hasFDerivAt (hK.mul hK)
  have h2 : HasDerivAt (fun s : ℝ =>
      reTraceCLM (selfCommutator (e + s • x) * selfCommutator (e + s • x))) _ 0 := h
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero, map_add]
  have hKs := conjTranspose_selfCommutator e
  set K := selfCommutator e with hKdef
  have t0 : reTraceCLM ((x * eᴴ + e * xᴴ - (xᴴ * e + eᴴ * x)) * K) =
      reTraceCLM (K * (x * eᴴ + e * xᴴ - (xᴴ * e + eᴴ * x))) := reTraceCLM_mul_comm _ _
  have t1 : reTraceCLM (K * (x * eᴴ)) = reTraceCLM (x * (eᴴ * K)) := by
    rw [reTraceCLM_mul_comm, mul_assoc]
  have t2 : reTraceCLM (K * (e * xᴴ)) = reTraceCLM (x * (eᴴ * K)) := by
    rw [← reTraceCLM_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hKs, mul_assoc]
  have t3 : reTraceCLM (K * (xᴴ * e)) = reTraceCLM (x * (K * eᴴ)) := by
    rw [← reTraceCLM_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hKs, reTraceCLM_mul_comm, ← mul_assoc, ← mul_assoc,
      reTraceCLM_mul_comm, ← mul_assoc]
  have t4 : reTraceCLM (K * (eᴴ * x)) = reTraceCLM (x * (K * eᴴ)) := by
    rw [← mul_assoc, reTraceCLM_mul_comm]
  rw [t0, mul_sub, mul_sub, mul_add, mul_add, map_sub, map_sub, map_add, map_add, t1, t2, t3, t4]
  ring

/-- **The equation of a greatest ratio.**  Let `L` be a complex Lie algebra of matrices closed
under the conjugate transpose.  If `e₀ ≠ 0` in `L` has the greatest ratio of the square length
of the self-commutator `K = e₀ e₀ᴴ - e₀ᴴ e₀` to the square of its own square length, then
`[K, e₀]` is a multiple of `e₀`: `tr (e₀ e₀ᴴ) [K, e₀] = tr (K K) e₀`. -/
theorem smul_selfCommutator_mul_sub_eq (L : Submodule ℂ (Matrix n n ℂ))
    (hbr : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L) (hstar : ∀ A ∈ L, Aᴴ ∈ L)
    {e₀ : Matrix n n ℂ} (he₀ : e₀ ∈ L)
    (hmax : ∀ e ∈ L,
      reTraceCLM (selfCommutator e * selfCommutator e) * reTraceCLM (e₀ * e₀ᴴ) ^ 2 ≤
        reTraceCLM (selfCommutator e₀ * selfCommutator e₀) * reTraceCLM (e * eᴴ) ^ 2)
    (h0 : e₀ ≠ 0) :
    reTraceCLM (e₀ * e₀ᴴ) • (selfCommutator e₀ * e₀ - e₀ * selfCommutator e₀) =
      reTraceCLM (selfCommutator e₀ * selfCommutator e₀) • e₀ := by
  have hKs := conjTranspose_selfCommutator e₀
  have hKL : selfCommutator e₀ ∈ L := hbr _ he₀ _ (hstar _ he₀)
  set K := selfCommutator e₀ with hKdef
  set N₀ := reTraceCLM (e₀ * e₀ᴴ) with hN₀def
  set F₀ := reTraceCLM (K * K) with hF₀def
  have hN₀ : 0 < N₀ := reTraceCLM_mul_conjTranspose_self_pos h0
  set W : Matrix n n ℂ := F₀ • e₀ - N₀ • (K * e₀ - e₀ * K) with hW
  have hWL : W ∈ L :=
    L.sub_mem (L.smul_of_tower_mem _ he₀) (L.smul_of_tower_mem _ (hbr _ hKL _ he₀))
  have hder : HasDerivAt (fun s : ℝ => F₀ * reTraceCLM ((e₀ + s • W) * (e₀ + s • W)ᴴ) ^ 2 -
      reTraceCLM (selfCommutator (e₀ + s • W) * selfCommutator (e₀ + s • W)) * N₀ ^ 2)
      (F₀ * (2 * N₀ * (2 * reTraceCLM (W * e₀ᴴ))) -
        4 * reTraceCLM (W * (e₀ᴴ * K - K * e₀ᴴ)) * N₀ ^ 2) 0 := by
    have h1 := ((hasDerivAt_reTraceCLM_mul_conjTranspose e₀ W).pow 2).const_mul F₀
    have h2 := (hasDerivAt_reTraceCLM_selfCommutator e₀ W).mul_const (N₀ ^ 2)
    have h3 := h1.sub h2
    simp only [zero_smul, add_zero] at h3
    refine h3.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rfl
  have hmin : IsLocalMin (fun s : ℝ => F₀ * reTraceCLM ((e₀ + s • W) * (e₀ + s • W)ᴴ) ^ 2 -
      reTraceCLM (selfCommutator (e₀ + s • W) * selfCommutator (e₀ + s • W)) * N₀ ^ 2) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have h1 := hmax (e₀ + s • W) (L.add_mem he₀ (L.smul_of_tower_mem _ hWL))
    simp only [zero_smul, add_zero]
    rw [← hKdef, ← hN₀def, ← hF₀def]
    linarith
  have hzero := hmin.hasDerivAt_eq_zero hder
  have hWs : Wᴴ = F₀ • e₀ᴴ - N₀ • (e₀ᴴ * K - K * e₀ᴴ) := by
    rw [hW, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, hKs, star_trivial, star_trivial]
  have hWW : reTraceCLM (W * Wᴴ) = 0 := by
    rw [hWs, mul_sub, mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    have : N₀ * (4 * (F₀ * reTraceCLM (W * e₀ᴴ) -
        N₀ * reTraceCLM (W * (e₀ᴴ * K - K * e₀ᴴ)))) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hN₀.ne'
    · linarith
  have hW0 := (reTraceCLM_mul_conjTranspose_self_eq_zero_iff W).mp hWW
  rw [hW, sub_eq_zero] at hW0
  exact hW0.symm

/-- **An `sl₂`-triple in a Lie algebra closed under the conjugate transpose.**  Let `L` be a
complex Lie algebra of matrices that contains the conjugate transpose of each of its elements.
If some matrix of `L` is not normal, then `L` contains an `sl₂`-triple `(h, e, f)`, with `f`
the conjugate transpose of `e` and `h` Hermitian. -/
theorem exists_isSl2Triple_of_conjTranspose_mem (L : Submodule ℂ (Matrix n n ℂ))
    (hbr : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L) (hstar : ∀ A ∈ L, Aᴴ ∈ L)
    (hna : ∃ A ∈ L, A * Aᴴ ≠ Aᴴ * A) :
    ∃ h ∈ L, ∃ e ∈ L, ∃ f ∈ L, IsSl2Triple h e f := by
  obtain ⟨A, hA, hAn⟩ := hna
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hAn
  obtain ⟨e₀, he₀, h0, hmax⟩ := exists_forall_selfCommutator_le L hA hA0
  have hkey := smul_selfCommutator_mul_sub_eq L hbr hstar he₀ hmax h0
  have hKs := conjTranspose_selfCommutator e₀
  have hKL : selfCommutator e₀ ∈ L := hbr _ he₀ _ (hstar _ he₀)
  set K := selfCommutator e₀ with hKdef
  set N₀ := reTraceCLM (e₀ * e₀ᴴ) with hN₀def
  set F₀ := reTraceCLM (K * K) with hF₀def
  have hN₀ : 0 < N₀ := reTraceCLM_mul_conjTranspose_self_pos h0
  have hF₀ : 0 < F₀ := by
    have hKA : selfCommutator A ≠ 0 := sub_ne_zero.mpr hAn
    have h1 : 0 < reTraceCLM (selfCommutator A * selfCommutator A) := by
      have := reTraceCLM_mul_conjTranspose_self_pos hKA
      rwa [conjTranspose_selfCommutator] at this
    have h2 := hmax A hA
    by_contra hneg
    have h3 : F₀ * reTraceCLM (A * Aᴴ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (sq_nonneg _)
    have h4 : 0 < reTraceCLM (selfCommutator A * selfCommutator A) * N₀ ^ 2 :=
      mul_pos h1 (pow_pos hN₀ 2)
    linarith
  have hK0 : K ≠ 0 := by
    intro h
    rw [hF₀def, h, mul_zero, map_zero] at hF₀
    exact lt_irrefl _ hF₀
  set c : ℝ := F₀ / N₀ with hc
  have hcpos : 0 < c := div_pos hF₀ hN₀
  have h1 : K * e₀ - e₀ * K = c • e₀ := by
    have : N₀ • (K * e₀ - e₀ * K) = N₀ • (c • e₀) := by
      rw [hkey, smul_smul, hc, mul_div_cancel₀ _ hN₀.ne']
    exact smul_right_injective _ hN₀.ne' this
  have h2 : K * e₀ᴴ - e₀ᴴ * K = -(c • e₀ᴴ) := by
    have := congrArg conjTranspose h1
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hKs, conjTranspose_smul,
      star_trivial] at this
    rw [← this, neg_sub]
  have hs : Real.sqrt (2 / c) * Real.sqrt (2 / c) = 2 / c :=
    Real.mul_self_sqrt (div_pos two_pos hcpos).le
  refine ⟨(2 / c) • K, L.smul_of_tower_mem _ hKL, Real.sqrt (2 / c) • e₀,
    L.smul_of_tower_mem _ he₀, Real.sqrt (2 / c) • e₀ᴴ, L.smul_of_tower_mem _ (hstar _ he₀),
    ⟨smul_ne_zero (div_pos two_pos hcpos).ne' hK0, ?_, ?_, ?_⟩⟩
  · rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, hs]
    rfl
  · rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (Real.sqrt (2 / c)) (2 / c), ← smul_sub, h1, smul_smul, two_nsmul, ← add_smul]
    congr 1
    field_simp
    ring
  · rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (Real.sqrt (2 / c)) (2 / c), ← smul_sub, h2, smul_neg, smul_smul, two_nsmul,
      ← add_smul]
    congr 2
    field_simp
    ring

end Gauge
