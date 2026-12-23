/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact operators and orthonormal sequences

A compact operator of a Hilbert space takes an orthonormal sequence `e` to a sequence that
tends to zero, and so does its adjoint.  Hence the conjugates of a compact operator `K` by the
reflections `R n` in the vectors `e n` tend to `K` in norm.  The shift along the sequence,
which takes `e n` to `e (n + 1)`, is a bounded operator for which this fails: its conjugates
by the reflections stay at distance at least `2` from it.
-/

noncomputable section

open Filter Topology

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The coefficients of a vector along an orthonormal sequence tend to zero. -/
theorem tendsto_inner_orthonormal {e : ℕ → H} (he : Orthonormal ℂ e) (x : H) :
    Tendsto (fun n => inner ℂ x (e n)) atTop (𝓝 0) := by
  have h := (he.inner_products_summable x).tendsto_atTop_zero
  have h2 : Tendsto (fun n => ‖inner ℂ x (e n)‖ ^ 2) atTop (𝓝 0) := by
    refine h.congr fun n => ?_
    rw [norm_inner_symm]
  have h3 : Tendsto (fun n => ‖inner ℂ x (e n)‖) atTop (𝓝 0) := by
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h4
    refine h4.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.2 h3

/-- A compact operator takes an orthonormal sequence to a sequence that tends to zero. -/
theorem tendsto_apply_orthonormal {K : H →L[ℂ] H} (hK : IsCompactOperator K) {e : ℕ → H}
    (he : Orthonormal ℂ e) : Tendsto (fun n => K (e n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsub⟩ := hK.image_closedBall_subset_compact 1
  have hmem : ∀ n, K (e n) ∈ C := fun n =>
    hsub ⟨e n, by rw [mem_closedBall_zero_iff, he.norm_eq_one n], rfl⟩
  refine hC.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun y _ hy => ?_
  obtain ⟨φ, hφ, hlim⟩ := hy.tendsto_subseq
  have h1 : Tendsto (fun k => inner ℂ y (K (e (φ k)))) atTop (𝓝 (inner ℂ y y)) :=
    ((continuous_const.inner continuous_id).tendsto y).comp hlim
  have h2 : Tendsto (fun k => inner ℂ y (K (e (φ k)))) atTop (𝓝 0) := by
    have h3 := (tendsto_inner_orthonormal he (ContinuousLinearMap.adjoint K y)).comp
      hφ.tendsto_atTop
    refine h3.congr fun k => ?_
    exact ContinuousLinearMap.adjoint_inner_left K (e (φ k)) y
  exact inner_self_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The adjoint of a compact operator takes an orthonormal sequence to a sequence that tends
to zero. -/
theorem tendsto_adjoint_apply_orthonormal {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    {e : ℕ → H} (he : Orthonormal ℂ e) :
    Tendsto (fun n => ContinuousLinearMap.adjoint K (e n)) atTop (𝓝 0) := by
  have hc : IsCompactOperator (K ∘L ContinuousLinearMap.adjoint K) :=
    hK.comp_clm (ContinuousLinearMap.adjoint K)
  have h1 := (tendsto_apply_orthonormal hc he).norm
  rw [norm_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    h2)
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : ‖ContinuousLinearMap.adjoint K (e n)‖ ^ 2 =
      RCLike.re (inner ℂ ((K ∘L ContinuousLinearMap.adjoint K) (e n)) (e n)) := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
  rw [h3]
  calc RCLike.re (inner ℂ ((K ∘L ContinuousLinearMap.adjoint K) (e n)) (e n))
      ≤ ‖inner ℂ ((K ∘L ContinuousLinearMap.adjoint K) (e n)) (e n)‖ := RCLike.re_le_norm _
    _ ≤ ‖(K ∘L ContinuousLinearMap.adjoint K) (e n)‖ * ‖e n‖ := norm_inner_le_norm _ _
    _ = ‖(K ∘L ContinuousLinearMap.adjoint K) (e n)‖ := by rw [he.norm_eq_one n, mul_one]

/-- The reflection `x ↦ x - 2 ⟪e, x⟫ e` in a unit vector `e`, as an operator. -/
def reflectionOp (e : H) : H →L[ℂ] H :=
  1 - (2 : ℂ) • (innerSL ℂ e).smulRight e

omit [CompleteSpace H] in
/-- The reflection in `e` takes `x` to `x - 2 ⟪e, x⟫ e`. -/
theorem reflectionOp_apply (e x : H) : reflectionOp e x = x - (2 * inner ℂ e x) • e := by
  simp only [reflectionOp, sub_apply, one_apply_eq_self, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- The reflection in a vector is its own adjoint. -/
theorem star_reflectionOp (e : H) : star (reflectionOp e) = reflectionOp e := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [reflectionOp_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, map_mul, inner_conj_symm]
  simp only [map_ofNat]
  ring

omit [CompleteSpace H] in
/-- The reflection in a unit vector is an involution. -/
theorem reflectionOp_mul_self {e : H} (he : ‖e‖ = 1) : reflectionOp e * reflectionOp e = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hee : inner ℂ e e = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  simp only [mul_apply_eq_comp, reflectionOp_apply, inner_sub_right, inner_smul_right, hee,
    one_apply_eq_self]
  module

/-- The reflection in a unit vector, as a unitary operator. -/
def reflection (e : H) (he : ‖e‖ = 1) : unitary (H →L[ℂ] H) :=
  ⟨reflectionOp e, by
    rw [Unitary.mem_iff, star_reflectionOp]
    exact ⟨reflectionOp_mul_self he, reflectionOp_mul_self he⟩⟩

/-- The reflection in a unit vector `e` is not a scalar when some nonzero vector is orthogonal
to `e`. -/
theorem reflection_ne_smul_one {e f : H} (he : ‖e‖ = 1) (hf : f ≠ 0) (hef : inner ℂ e f = 0) :
    ¬ ∃ z : ℂ, (reflection e he : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  rintro ⟨z, hz⟩
  have hee : inner ℂ e e = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have h1 : z • f = f := by
    have h := congrArg (fun A : H →L[ℂ] H => A f) hz
    change reflectionOp e f = (z • (1 : H →L[ℂ] H)) f at h
    rw [reflectionOp_apply, hef, mul_zero, zero_smul, sub_zero, smul_apply,
      one_apply_eq_self] at h
    exact h.symm
  have h2 : z • e = -e := by
    have h := congrArg (fun A : H →L[ℂ] H => A e) hz
    change reflectionOp e e = (z • (1 : H →L[ℂ] H)) e at h
    rw [reflectionOp_apply, hee, mul_one, smul_apply, one_apply_eq_self] at h
    rw [← h]
    module
  have hz1 : z = 1 := by
    have h : (z - 1) • f = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hf)
  have hz2 : z = -1 := by
    have h : (z + 1) • e = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h).resolve_right he0)
  rw [hz1] at hz2
  norm_num at hz2

/-- The conjugate of an operator `A` by the reflection in a unit vector `e` differs from `A`
by at most `6 ‖A e‖ + 2 ‖A† e‖`. -/
theorem norm_conj_reflection_sub_le {e : H} (he : ‖e‖ = 1) (A : H →L[ℂ] H) :
    ‖star (reflection e he : H →L[ℂ] H) * A * (reflection e he : H →L[ℂ] H) - A‖ ≤
      6 * ‖A e‖ + 2 * ‖ContinuousLinearMap.adjoint A e‖ := by
  change ‖star (reflectionOp e) * A * reflectionOp e - A‖ ≤ _
  rw [star_reflectionOp]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : (reflectionOp e * A * reflectionOp e - A) x =
      -((2 * inner ℂ e x) • A e) - (2 * inner ℂ (ContinuousLinearMap.adjoint A e) x) • e +
        (4 * inner ℂ e x * inner ℂ e (A e)) • e := by
    simp only [sub_apply, mul_apply_eq_comp, reflectionOp_apply, map_sub, map_smul,
      ContinuousLinearMap.adjoint_inner_left]
    module
  have h1 : ‖inner ℂ e x‖ ≤ ‖x‖ := by
    calc ‖inner ℂ e x‖ ≤ ‖e‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ := by rw [he, one_mul]
  have h2 : ‖inner ℂ (ContinuousLinearMap.adjoint A e) x‖ ≤
      ‖ContinuousLinearMap.adjoint A e‖ * ‖x‖ := norm_inner_le_norm _ _
  have h3 : ‖inner ℂ e (A e)‖ ≤ ‖A e‖ := by
    calc ‖inner ℂ e (A e)‖ ≤ ‖e‖ * ‖A e‖ := norm_inner_le_norm _ _
      _ = ‖A e‖ := by rw [he, one_mul]
  rw [hx]
  calc ‖-((2 * inner ℂ e x) • A e) - (2 * inner ℂ (ContinuousLinearMap.adjoint A e) x) • e +
        (4 * inner ℂ e x * inner ℂ e (A e)) • e‖
      ≤ ‖(2 * inner ℂ e x) • A e‖ + ‖(2 * inner ℂ (ContinuousLinearMap.adjoint A e) x) • e‖ +
        ‖(4 * inner ℂ e x * inner ℂ e (A e)) • e‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
        rw [norm_neg]
    _ = 2 * ‖inner ℂ e x‖ * ‖A e‖ + 2 * ‖inner ℂ (ContinuousLinearMap.adjoint A e) x‖ +
        4 * ‖inner ℂ e x‖ * ‖inner ℂ e (A e)‖ := by
        simp only [norm_smul, norm_mul, he, mul_one, Complex.norm_ofNat]
    _ ≤ 2 * ‖x‖ * ‖A e‖ + 2 * (‖ContinuousLinearMap.adjoint A e‖ * ‖x‖) +
        4 * ‖x‖ * ‖A e‖ := by
        gcongr
    _ = (6 * ‖A e‖ + 2 * ‖ContinuousLinearMap.adjoint A e‖) * ‖x‖ := by ring

/-- The conjugates of a compact operator by the reflections in the vectors of an orthonormal
sequence tend to the operator in norm. -/
theorem tendsto_conj_reflection {K : H →L[ℂ] H} (hK : IsCompactOperator K) {e : ℕ → H}
    (he : Orthonormal ℂ e) :
    Tendsto (fun n => star (reflection (e n) (he.norm_eq_one n) : H →L[ℂ] H) * K *
      (reflection (e n) (he.norm_eq_one n) : H →L[ℂ] H)) atTop (𝓝 K) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_conj_reflection_sub_le (he.norm_eq_one n) K) ?_)
  have h := (((tendsto_apply_orthonormal hK he).norm).const_mul 6).add
    (((tendsto_adjoint_apply_orthonormal hK he).norm).const_mul 2)
  simpa only [norm_zero, mul_zero, add_zero] using h

/-- The shift along an orthonormal sequence `e`: the operator `x ↦ ∑ ⟪e n, x⟫ e (n + 1)`. -/
def shift {e : ℕ → H} (he : Orthonormal ℂ e) : H →L[ℂ] H :=
  (he.comp (· + 1) (add_left_injective 1)).orthogonalFamily.linearIsometry.toContinuousLinearMap
    ∘L ContinuousLinearMap.adjoint he.orthogonalFamily.linearIsometry.toContinuousLinearMap

/-- The shift along an orthonormal sequence takes each vector of the sequence to the next. -/
theorem shift_apply {e : ℕ → H} (he : Orthonormal ℂ e) (n : ℕ) : shift he (e n) = e (n + 1) := by
  have h1 : he.orthogonalFamily.linearIsometry (lp.single 2 n (1 : ℂ)) = e n := by
    rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply,
      one_smul]
  have h2 : ContinuousLinearMap.adjoint he.orthogonalFamily.linearIsometry.toContinuousLinearMap
      (e n) = lp.single 2 n (1 : ℂ) := by
    have h3 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      he.orthogonalFamily.linearIsometry.toContinuousLinearMap).1
      he.orthogonalFamily.linearIsometry.norm_map
    rw [← h1]
    exact congrArg (fun F => F (lp.single 2 n (1 : ℂ))) h3
  rw [shift, ContinuousLinearMap.comp_apply, h2]
  change (he.comp (· + 1) (add_left_injective 1)).orthogonalFamily.linearIsometry
    (lp.single 2 n (1 : ℂ)) = e (n + 1)
  rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply,
    one_smul]
  rfl

/-- The conjugate of the shift along an orthonormal sequence by the reflection in a vector of
the sequence is at distance at least `2` from the shift. -/
theorem two_le_norm_conj_reflection_shift_sub {e : ℕ → H} (he : Orthonormal ℂ e) (n : ℕ) :
    2 ≤ ‖star (reflection (e n) (he.norm_eq_one n) : H →L[ℂ] H) * shift he *
      (reflection (e n) (he.norm_eq_one n) : H →L[ℂ] H) - shift he‖ := by
  change 2 ≤ ‖star (reflectionOp (e n)) * shift he * reflectionOp (e n) - shift he‖
  rw [star_reflectionOp]
  have hee : inner ℂ (e n) (e n) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he.norm_eq_one n]
    norm_num
  have h0 : inner ℂ (e n) (e (n + 1)) = 0 := he.2 (Nat.succ_ne_self n).symm
  have hx : (reflectionOp (e n) * shift he * reflectionOp (e n) - shift he) (e n) =
      -((2 : ℂ) • e (n + 1)) := by
    simp only [sub_apply, mul_apply_eq_comp, reflectionOp_apply, map_sub, map_smul,
      shift_apply, hee, h0]
    module
  have h := ContinuousLinearMap.le_opNorm
    (reflectionOp (e n) * shift he * reflectionOp (e n) - shift he) (e n)
  rw [hx, norm_neg, norm_smul, he.norm_eq_one n, he.norm_eq_one (n + 1), mul_one, mul_one,
    Complex.norm_ofNat] at h
  exact h

/-- The Hilbert space of the square summable sequences of complex numbers has an orthonormal
sequence. -/
theorem exists_orthonormal_lp : ∃ e : ℕ → lp (fun _ : ℕ => ℂ) 2, Orthonormal ℂ e :=
  ⟨_, (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))).orthonormal⟩

end KTheory

end
