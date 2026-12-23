/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Isometries that push a basis to infinity

On an infinite-dimensional Hilbert space there is a strongly continuous family of isometries `V s`,
for real numbers `s`, with `V 0 = 1`, whose adjoints are strongly continuous and tend strongly to
zero for `s → ∞`.  It moves the vectors `b (i, n)` of a basis, for `n = 0, 1, …`, along a curve of
unit vectors through `b (i, 0), b (i, 1), …`.  The vectors with large `n` move first and fastest,
so that two of them stay orthogonal.

## Main definitions

* `Supplements.ShiftIsometry.push`: the isometries.

## Main results

* `Supplements.ShiftIsometry.tendsto_push`, `Supplements.ShiftIsometry.tendsto_pull`: strong
  continuity of the isometries and of their adjoints.
* `Supplements.ShiftIsometry.tendsto_pull_atTop`: the adjoints tend to zero.
* `Supplements.ShiftIsometry.exists_basis`: a basis that is indexed in this way.
-/

noncomputable section

open ContinuousLinearMap Filter Finset
open scoped InnerProductSpace Topology

namespace Supplements.ShiftIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operators of norm at most one that converge at a vector converge at vectors that tend to it. -/
theorem tendsto_apply {T : Type*} {l : Filter T} {F : T → H →L[ℂ] H} {g : T → H} {x y : H}
    (hF : ∀ t z, ‖F t z‖ ≤ ‖z‖) (hx : Tendsto (F · x) l (𝓝 y)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun t => F t (g t)) l (𝓝 y) := by
  have h : Tendsto (fun t => F t (g t - x)) l (𝓝 0) :=
    squeeze_zero_norm (fun t => hF t _) (tendsto_iff_norm_sub_tendsto_zero.1 hg)
  simpa using h.add hx

/-- Operators of norm at most one converge at each vector when they do at those of a basis. -/
theorem tendsto_of_basis {T J : Type*} {l : Filter T} {F : T → H →L[ℂ] H} {G : H →L[ℂ] H}
    (hF : ∀ t z, ‖F t z‖ ≤ ‖z‖) (b : HilbertBasis J ℂ H)
    (h : ∀ j, Tendsto (F · (b j)) l (𝓝 (G (b j)))) (x : H) : Tendsto (F · x) l (𝓝 (G x)) := by
  have hc : IsClosed {x | Tendsto (F · x) l (𝓝 (G x))} :=
    (LipschitzWith.uniformEquicontinuous (fun t => F t) _ fun t =>
      AddMonoidHomClass.lipschitz_of_bound (F t) 1 fun z =>
        (hF t z).trans_eq (one_mul _).symm).equicontinuous.isClosed_setOfPred_tendsto G.continuous
  have hx : x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := b.dense_span ▸ trivial
  refine hc.closure_subset_iff.2 (fun y hy => ?_) hx
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h j
  | zero => simpa using tendsto_const_nhds
  | add y z _ _ hy hz => simpa using Tendsto.add hy hz
  | smul c y _ hy => simpa using Tendsto.const_smul hy c

/-! ### A curve through the vectors of a basis -/

/-- The weight of an integer at the distance `x`. -/
def weight (x : ℝ) : ℝ := √(1 - |x|)

/-- The weight is continuous. -/
theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

/-- The weight at the distance one or more is zero. -/
theorem weight_eq_zero {x : ℝ} (h : 1 ≤ |x|) : weight x = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by linarith)

variable {J : Type*} (b : HilbertBasis (J × ℕ) ℂ H)

/-- A curve of unit vectors, which passes through those of the basis. -/
def curve (i : J) (p : ℝ) : H :=
  ∑ᶠ m : ℕ, (weight (p - m) : ℂ) • b (i, m)

/-- The curve as a finite sum. -/
theorem curve_eq (i : J) {p : ℝ} {N : ℕ} (h : p ≤ N) :
    curve b i p = ∑ m ∈ range (N + 1), (weight (p - m) : ℂ) • b (i, m) := by
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  contrapose! hm
  have hm : (N : ℝ) + 1 ≤ m := by exact_mod_cast not_lt.1 (mt mem_range.2 hm)
  have : weight (p - m) = 0 := weight_eq_zero (le_abs.2 (.inr (by linarith)))
  simp [this]

/-- The curve is continuous. -/
theorem continuous_curve (i : J) : Continuous (curve b i) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt p
  refine ContinuousAt.congr (f := fun p : ℝ =>
    ∑ m ∈ range (N + 1), (weight (p - m) : ℂ) • b (i, m)) ?_ ?_
  · have := continuous_weight
    fun_prop
  · filter_upwards [eventually_lt_nhds hN] with q hq using (curve_eq b i hq.le).symm

/-- At an integer the curve is at the vector of the basis. -/
theorem curve_natCast (i : J) (n : ℕ) : curve b i n = b (i, n) := by
  rw [curve_eq b i le_rfl, sum_range_succ, sum_eq_zero, zero_add]
  · simp [weight]
  · intro m hm
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hm
    rw [weight_eq_zero (le_abs.2 (.inl (by linarith))), Complex.ofReal_zero, zero_smul]

/-- The squares of the weights at a point have the sum one. -/
theorem sum_weight_mul_self {p : ℝ} (hp : 0 ≤ p) {N : ℕ} (h : p ≤ N) :
    ∑ m ∈ range (N + 2), weight (p - m) * weight (p - m) = 1 := by
  have hk := Nat.floor_le hp
  have hk' := Nat.lt_floor_add_one p
  set k := ⌊p⌋₊
  have hkN : k ≤ N := by exact_mod_cast hk.trans h
  have h₁ : |p - k| = p - k := abs_of_nonneg (by linarith)
  have h₂ : |p - (k + 1 : ℕ)| = k + 1 - p := by
    rw [abs_sub_comm, abs_of_nonneg] <;> push_cast <;> linarith
  rw [sum_eq_add (a := k) (b := k + 1) (by omega)]
  · unfold weight
    rw [h₁, h₂, Real.mul_self_sqrt, Real.mul_self_sqrt] <;> linarith
  · rintro m - ⟨hm₁, hm₂⟩
    rw [weight_eq_zero, zero_mul]
    obtain hm | hm : m + 1 ≤ k ∨ k + 2 ≤ m := by omega
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
      exact le_abs.2 (.inl (by linarith))
    · have : (k : ℝ) + 2 ≤ m := by exact_mod_cast hm
      exact le_abs.2 (.inr (by linarith))
  · exact fun h => absurd (mem_range.2 (by omega)) h
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-! ### The positions -/

/-- The position at the time `s` of the vector that starts at `n`. -/
def position (s : ℝ) (n : ℕ) : ℝ := n + max 0 (2 ^ n * s - 1)

/-- The vectors move away from zero. -/
theorem le_position (s : ℝ) (n : ℕ) : n ≤ position s n :=
  le_add_of_nonneg_right (le_max_left _ _)

/-- The position depends continuously on the time. -/
theorem continuous_position (n : ℕ) : Continuous (position · n) := by
  unfold position
  fun_prop

/-- Two vectors have no weight at a common integer. -/
theorem weight_mul_weight (s : ℝ) {n k : ℕ} (h : n < k) (m : ℕ) :
    weight (position s n - m) * weight (position s k - m) = 0 := by
  by_contra! hm
  have h₁ := abs_lt.1 (not_le.1 (mt weight_eq_zero (left_ne_zero_of_mul hm)))
  have h₂ := abs_lt.1 (not_le.1 (mt weight_eq_zero (right_ne_zero_of_mul hm)))
  have hk : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
  obtain hs | hs := le_or_gt (2 ^ n * s) 1
  · have h₃ : position s n = n := by rw [position, max_eq_left (by linarith), add_zero]
    rw [h₃] at h₁
    have h₄ : (m : ℝ) < n + 1 := by linarith
    have h₅ : (m : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h₄)
    linarith [le_position s k]
  · have h₃ : position s n = n + (2 ^ n * s - 1) := by rw [position, max_eq_right (by linarith)]
    have h₄ : k + (2 ^ k * s - 1) ≤ position s k := add_le_add_right (le_max_right _ _) _
    have hs₀ : 0 ≤ s := le_of_mul_le_mul_left (by linarith) (pow_pos (zero_lt_two (α := ℝ)) n)
    have h₅ : 2 * (2 ^ n * s) ≤ 2 ^ k * s := by
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hs₀
    linarith

variable [DecidableEq J]

/-- The coordinates of a vector of the curve. -/
theorem inner_curve (i k : J) (m : ℕ) (p : ℝ) :
    ⟪b (i, m), curve b k p⟫_ℂ = if i = k then (weight (p - m) : ℂ) else 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max p m)
  have hm : m < N + 1 := by
    exact_mod_cast ((le_max_right _ _).trans_lt hN).trans (lt_add_one _)
  rw [curve_eq b k ((le_max_left _ _).trans hN.le), inner_sum]
  simp [-Complex.coe_smul, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, Prod.ext_iff,
    ite_and, hm]

/-- The inner products of the vectors of the curves. -/
theorem inner_curve_curve (i k : J) {p q : ℝ} {N : ℕ} (h : p ≤ N) : ⟪curve b i p, curve b k q⟫_ℂ =
    if i = k then ((∑ m ∈ range (N + 1), weight (p - m) * weight (q - m) : ℝ) : ℂ) else 0 := by
  rw [curve_eq b i h, sum_inner]
  split_ifs with hk <;> simp [-Complex.coe_smul, inner_smul_left, inner_curve, hk]

/-- The moved vectors are orthonormal. -/
theorem orthonormal_curve (s : ℝ) :
    Orthonormal ℂ fun j : J × ℕ => curve b j.1 (position s j.2) := by
  refine orthonormal_iff_ite.2 fun ⟨i, n⟩ ⟨k, l⟩ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (position s n)
  rw [inner_curve_curve b i k (hN.le.trans (by simp : (N : ℝ) ≤ (N + 1 : ℕ)))]
  obtain rfl | hik := eq_or_ne i k
  · obtain rfl | hnl := eq_or_ne n l
    · rw [if_pos rfl, if_pos rfl,
        sum_weight_mul_self (n.cast_nonneg.trans (le_position s n)) hN.le, Complex.ofReal_one]
    · rw [if_pos rfl, if_neg (by simpa using hnl), sum_eq_zero, Complex.ofReal_zero]
      intro m _
      obtain h | h := hnl.lt_or_gt
      · exact weight_mul_weight s h m
      · exact (mul_comm _ _).trans (weight_mul_weight s h m)
  · rw [if_neg hik, if_neg (by simp [hik])]

variable [CompleteSpace H]

/-! ### The isometries -/

/-- The isometry that moves the vectors of the basis along the curves. -/
def push (s : ℝ) : H →ₗᵢ[ℂ] H :=
  (orthonormal_curve b s).orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

/-- The isometry at the vectors of the basis. -/
theorem push_apply (s : ℝ) (j : J × ℕ) : push b s (b j) = curve b j.1 (position s j.2) := by
  simp [push, b.repr_self]

/-- At the time zero the isometry is the identity. -/
theorem push_zero : (push b 0).toContinuousLinearMap = 1 := by
  refine ContinuousLinearMap.ext_on (s := Set.range b)
    (dense_iff_closure_eq.2 (congrArg SetLike.coe b.dense_span)) ?_
  rintro _ ⟨j, rfl⟩
  have : position 0 j.2 = j.2 := by simp [position]
  exact (push_apply b 0 j).trans (this ▸ curve_natCast b _ _)

/-- The isometries are strongly continuous. -/
theorem tendsto_push (s : ℝ) (x : H) : Tendsto (push b · x) (𝓝 s) (𝓝 (push b s x)) :=
  tendsto_of_basis (F := fun s => (push b s).toContinuousLinearMap)
    (G := (push b s).toContinuousLinearMap) (fun s z => ((push b s).norm_map z).le) b
    (fun j => by
      simpa [push_apply] using!
        ((continuous_curve b j.1).comp (continuous_position j.2)).tendsto s) x

/-- The adjoint of the isometry. -/
def pull (s : ℝ) : H →L[ℂ] H :=
  adjoint (push b s).toContinuousLinearMap

/-- The adjoints have norm at most one. -/
theorem norm_pull_le (s : ℝ) (x : H) : ‖pull b s x‖ ≤ ‖x‖ := by
  refine ((pull b s).le_of_opNorm_le ?_ x).trans_eq (one_mul _)
  rw [pull, LinearIsometryEquiv.norm_map]
  exact (push b s).norm_toContinuousLinearMap_le

/-- The adjoints at the vectors of the basis. -/
theorem pull_apply (s : ℝ) (i : J) (m : ℕ) : pull b s (b (i, m)) =
    ∑ n ∈ range (m + 1), (weight (position s n - m) : ℂ) • b (i, n) := by
  refine b.repr.injective (lp.ext (funext fun ⟨k, n⟩ => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, pull, adjoint_inner_right]
  change ⟪push b s (b (k, n)), _⟫_ℂ = _
  rw [push_apply, ← inner_conj_symm, inner_curve, inner_sum]
  simp [-Complex.coe_smul, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, Prod.ext_iff,
    ite_and]
  obtain rfl | hk := eq_or_ne i k
  · obtain hn | hn := le_or_gt n m
    · simp [hn]
    · have hn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have := weight_eq_zero (x := position s n - m)
        (le_abs.2 (.inl (by linarith [le_position s n])))
      simp [this]
  · simp [hk, hk.symm]

/-- The adjoints are strongly continuous. -/
theorem tendsto_pull (s : ℝ) (x : H) : Tendsto (pull b · x) (𝓝 s) (𝓝 (pull b s x)) :=
  tendsto_of_basis (norm_pull_le b) b (fun ⟨i, m⟩ => by
    simp only [pull_apply]
    exact tendsto_finsetSum _ fun n _ => ((Complex.continuous_ofReal.comp (continuous_weight.comp
      ((continuous_position n).sub continuous_const))).tendsto s).smul_const _) x

/-- The adjoints tend strongly to zero. -/
theorem tendsto_pull_atTop (x : H) : Tendsto (pull b · x) atTop (𝓝 0) :=
  tendsto_of_basis (G := 0) (norm_pull_le b) b (fun ⟨i, m⟩ => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ((m : ℝ) + 2)] with s hs
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [pull_apply]
    refine (sum_eq_zero fun n _ => ?_).symm
    have h₁ : s ≤ 2 ^ n * s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    have h₂ : n + (2 ^ n * s - 1) ≤ position s n := add_le_add_right (le_max_right _ _) _
    have h₃ : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [weight_eq_zero (le_abs.2 (.inl (by linarith))), Complex.ofReal_zero, zero_smul]) x

omit [DecidableEq J] in
/-- An infinite-dimensional Hilbert space has a basis whose vectors come in sequences. -/
theorem exists_basis (h : ¬ FiniteDimensional ℂ H) :
    ∃ J : Set H, Nonempty (HilbertBasis (J × ℕ) ℂ H) := by
  obtain ⟨J, b, -⟩ := exists_hilbertBasis ℂ H
  have : Infinite J := not_finite_iff_infinite.1 fun _ => h (by
    have := Fintype.ofFinite J
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  obtain ⟨e⟩ : Nonempty (J × ℕ ≃ J) := Cardinal.eq.1 (by
    simp [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk J)])
  exact ⟨J, ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp b, b.dense_span])⟩⟩

end Supplements.ShiftIsometry
