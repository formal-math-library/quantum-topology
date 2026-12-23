/-
Operators over a line which are known on test functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLinear

/-!
# Operators which are known on test functions

Let `R` be the inverse of an operator over a line.  An operator `1 + b R` is bounded below if this
is so on test functions, and it is enough to know its values up to small errors there.  The same is
true for its complex linear part and for its adjoint.

## Main definition

* `FurtherProofs.InstantonKnot.IsKnownOn R T η x ℓ`: the operator `T R⁻¹` takes the test functions
  `x` to `ℓ`, up to errors.

## Main results

* `FurtherProofs.InstantonKnot.IsKnownOn.isBelow`,
  `FurtherProofs.InstantonKnot.IsKnownOn.staysBelow`: bounds below.
* `FurtherProofs.InstantonKnot.IsKnownOn.sum`, `FurtherProofs.InstantonKnot.IsKnownOn.adjoint`:
  direct sums and adjoints.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Normed

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {R T A : X →L[ℝ] X} {η c : ℝ}
  {x ℓ : ι → X}

/-- The operator `T R⁻¹` takes the test functions `x` to `ℓ`, up to errors, and the values of `R⁻¹`
on test functions are dense. -/
def IsKnownOn (R T : X →L[ℝ] X) (η : ℝ) (x ℓ : ι → X) : Prop :=
  ∃ f : ι → X, DenseRange f ∧ ∀ i, R (f i) = x i ∧ ‖T (f i) - ℓ i‖ ≤ η * ‖x i‖

/-- Further bounded terms. -/
theorem IsKnownOn.add_comp (h : IsKnownOn R T η x ℓ) (B : X →L[ℝ] X) :
    IsKnownOn R (T + B ∘L R) η x fun i => ℓ i + B (x i) := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨f, hf, fun i => ⟨(h1 i).1, (le_of_eq (congrArg norm ?_)).trans (h1 i).2⟩⟩
  rw [add_apply, ContinuousLinearMap.comp_apply, (h1 i).1, add_sub_add_right_eq_sub]

/-- Bounds below on test functions, for the values of `R`. -/
theorem IsKnownOn.mul_norm_le (h : IsKnownOn R T η x ℓ) (hc : ∀ i, c * ‖x i‖ ≤ ‖ℓ i‖) (g : X) :
    (c - η) * ‖R g‖ ≤ ‖T g‖ := by
  obtain ⟨f, hf, h1⟩ := h
  refine hf.induction_on g (isClosed_le (by fun_prop) (by fun_prop)) fun i => ?_
  have h4 := norm_sub_norm_le (ℓ i) (T (f i))
  rw [norm_sub_rev] at h4
  rw [(h1 i).1]
  linarith [(h1 i).2, hc i]

/-- An operator `1 + A R` is bounded below if this is so for the values of `R`. -/
theorem isBelow_of_mul_norm_le (hT : T = .id ℝ X + A ∘L R) (hc : 0 < c)
    (h : ∀ f, c * ‖R f‖ ≤ ‖T f‖) : IsBelow T := by
  refine ⟨(1 + ‖A‖ / c)⁻¹, by positivity, fun f => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h4 : f = T f - A (R f) := by
    rw [hT]
    exact (add_sub_cancel_right _ _).symm
  have h5 : ‖f‖ ≤ ‖T f‖ + ‖A‖ * ‖R f‖ := by
    conv_lhs => rw [h4]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (A.le_opNorm _))
  have h6 : ‖A‖ * ‖R f‖ ≤ ‖A‖ / c * ‖T f‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc ‖A‖ * ‖R f‖ * c = ‖A‖ * (c * ‖R f‖) := by ring
      _ ≤ ‖A‖ * ‖T f‖ := mul_le_mul_of_nonneg_left (h f) (norm_nonneg _)
  linarith

/-- **Bounds below** on test functions. -/
theorem IsKnownOn.isBelow (h : IsKnownOn R T η x ℓ) (hT : T = .id ℝ X + A ∘L R)
    (hc : ∀ i, c * ‖x i‖ ≤ ‖ℓ i‖) (hη : η < c) : IsBelow T :=
  isBelow_of_mul_norm_le hT (sub_pos.2 hη) (h.mul_norm_le hc)

end Normed

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R T A : PathOperator H}
  {J c : ℝ →ᵇ H →L[ℝ] H} {η : ℝ} {x ℓ : ι → SquarePaths H}

/-- The way to complex linear operators, on test functions. -/
theorem IsKnownOn.exists_path (h : IsKnownOn R T η x ℓ) (hT : T = .id ℝ _ + A ∘L R) (hη : 0 ≤ η)
    (hR : Function.Injective R) (hJ : CommutesUpTo R J c) (hJJ : J * J = -1) {j : ι → ι}
    (hj : ∀ i, x (j i) = fibreMul volume 2 J (x i)) :
    let P : PathOperator H := fibreMul volume 2 J
    ∃ L : ℝ → PathOperator H, (∀ z, L z = .id ℝ _ +
        (A - (z / 2) • (A + P ∘L (fibreMul volume 2 c + A ∘L P))) ∘L R) ∧
      (∀ z f f', R f' = P (R f) → L z f = T f - (z / 2) • (T f + P (T f'))) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, IsKnownOn R (L z) ((1 + ‖P‖ ^ 2) * η) x
        fun i => ℓ i - (z / 2) • (ℓ i + P (ℓ (j i))) := by
  intro P
  set C : PathOperator H := fibreMul volume 2 c
  have hPP (f : SquarePaths H) : P (P f) = -f := by
    change fibreMul volume 2 J (fibreMul volume 2 J f) = _
    rw [← fibreMul_mul, hJJ, map_neg, neg_apply, fibreMul_one]
  have h1 (f f' : SquarePaths H) (hf : R f' = P (R f)) : f' = P f + C (R f) :=
    hR (hf.trans (hJ f).symm)
  have h2 (z : ℝ) (f : SquarePaths H) : (ContinuousLinearMap.id ℝ (SquarePaths H) +
      (A - (z / 2) • (A + P ∘L (C + A ∘L P))) ∘L R) f =
        T f - (z / 2) • (T f + P (T (P f + C (R f)))) := by
    have h4 : T (P f + C (R f)) = P f + C (R f) + A (P (R f)) := by
      rw [hT]
      exact congrArg (_ + A ·) (hJ f)
    have h5 : T f = f + A (R f) := by rw [hT]; rfl
    rw [h4, h5, map_add, map_add, hPP]
    change f + (A (R f) - (z / 2) • (A (R f) + P (C (R f) + A (P (R f))))) = _
    rw [map_add]
    module
  refine ⟨_, fun z => rfl, fun z f f' hf => by rw [h1 f f' hf, h2], fun z hz => ?_⟩
  obtain ⟨f, hf, h4⟩ := h
  refine ⟨f, hf, fun i => ⟨(h4 i).1, ?_⟩⟩
  have h6 : f (j i) = P (f i) + C (R (f i)) := h1 _ _ (by rw [(h4 _).1, (h4 i).1, hj])
  have h7 : T (f i) - (z / 2) • (T (f i) + P (T (f (j i)))) -
      (ℓ i - (z / 2) • (ℓ i + P (ℓ (j i)))) = (1 - z / 2) • (T (f i) - ℓ i) -
        (z / 2) • P (T (f (j i)) - ℓ (j i)) := by
    rw [map_sub]
    module
  have h8 : ‖T (f (j i)) - ℓ (j i)‖ ≤ η * (‖P‖ * ‖x i‖) := (h4 _).2.trans
    (mul_le_mul_of_nonneg_left ((congrArg norm (hj i)).trans_le (P.le_opNorm _)) hη)
  rw [h2, ← h6, h7]
  calc _ ≤ ‖(1 - z / 2) • (T (f i) - ℓ i)‖ + ‖(z / 2) • P (T (f (j i)) - ℓ (j i))‖ :=
        norm_sub_le _ _
    _ ≤ 1 * (η * ‖x i‖) + 1 * (‖P‖ * (η * (‖P‖ * ‖x i‖))) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine add_le_add (mul_le_mul ?_ (h4 i).2 (norm_nonneg _) zero_le_one) (mul_le_mul ?_
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h8 (norm_nonneg _))) (norm_nonneg _)
          zero_le_one) <;> rw [abs_le] <;> constructor <;> linarith [hz.1, hz.2]
    _ = _ := by ring

/-- **Operators which become complex linear** stay bounded below if they do so on test
functions. -/
theorem IsKnownOn.staysBelow (h : IsKnownOn R T η x ℓ) (hT : T = .id ℝ _ + A ∘L R) (hη : 0 ≤ η)
    (hR : Function.Injective R) (hJ : CommutesUpTo R J c) (hJJ : J * J = -1) {j : ι → ι}
    (hj : ∀ i, x (j i) = fibreMul volume 2 J (x i)) {δ : ℝ} (hδ : ∀ (z : unitInterval) (i : ι),
      δ * ‖x i‖ ≤ ‖ℓ i - (z / 2 : ℝ) • (ℓ i + fibreMul volume 2 J (ℓ (j i)))‖)
    (hηδ : (1 + ‖fibreMul (V := H) (volume : Measure ℝ) 2 J‖ ^ 2) * η < δ) :
    StaysBelow R J T := by
  obtain ⟨L, h1, h2, h3⟩ := h.exists_path hT hη hR hJ hJJ hj
  intro z
  obtain ⟨b, hb, h6⟩ := (h3 z z.2).isBelow (h1 z) (hδ z) hηδ
  exact ⟨b, hb, fun g g' hg => (h6 g).trans_eq (congrArg norm (h2 z g g' hg))⟩

variable {H' ι' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R' T' : PathOperator H'}
  {x' ℓ' : ι' → SquarePaths H'}

/-- The norms of pairs of paths. -/
theorem norm_sq_lpProd_symm (f : SquarePaths H × SquarePaths H') :
    ‖(lpProd H H' volume).symm f‖ ^ 2 = ‖f.1‖ ^ 2 + ‖f.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_add_inner_lpProd,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Direct sums.** -/
theorem IsKnownOn.sum (h : IsKnownOn R T η x ℓ) (h' : IsKnownOn R' T' η x' ℓ') (hη : 0 ≤ η) :
    IsKnownOn (greenSum R R') (greenSum T T') η
      (fun i : ι × ι' => (lpProd H H' volume).symm (x i.1, x' i.2))
        fun i => (lpProd H H' volume).symm (ℓ i.1, ℓ' i.2) := by
  obtain ⟨f, hf, h1⟩ := h
  obtain ⟨f', hf', h2⟩ := h'
  refine ⟨fun i => (lpProd H H' volume).symm (f i.1, f' i.2),
    (lpProd H H' volume).symm.surjective.denseRange.comp (hf.prodMap hf')
      (lpProd H H' volume).symm.continuous, fun i => ⟨?_, ?_⟩⟩
  · refine (lpProd H H' volume).injective ?_
    rw [lpProd_greenSum, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (h1 _).1 (h2 _).1
  · have h3 : greenSum T T' ((lpProd H H' volume).symm (f i.1, f' i.2)) -
        (lpProd H H' volume).symm (ℓ i.1, ℓ' i.2) =
          (lpProd H H' volume).symm (T (f i.1) - ℓ i.1, T' (f' i.2) - ℓ' i.2) := by
      refine (lpProd H H' volume).injective ?_
      rw [map_sub, lpProd_greenSum]
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h3, norm_sq_lpProd_symm, mul_pow, norm_sq_lpProd_symm, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 _).2 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h2 _).2 2)

/-- **Adjoints**, where the formal adjoint takes the test functions `x` to `m`. -/
theorem IsKnownOn.adjoint [CompleteSpace H] {b : ℝ →ᵇ H →L[ℝ] H} {m : ι → SquarePaths H}
    (h : ∀ i, ∃ f, R f = x i ∧ ‖greenOperator R b f - ℓ i‖ ≤ η * ‖x i‖) (hx : DenseRange x)
    (hη : 0 ≤ η) (hm : ∀ i j, ⟪ℓ i, x j⟫ = ⟪x i, m j⟫) {g : ι → SquarePaths H} (hg : DenseRange g)
    (hgx : ∀ i, ContinuousLinearMap.adjoint R (g i) = x i) :
    IsKnownOn (ContinuousLinearMap.adjoint R)
      (greenOperator (ContinuousLinearMap.adjoint R) (adjointTerm b)) η x m := by
  choose f h1 using h
  refine ⟨g, hg, fun j => ⟨hgx j, ?_⟩⟩
  set w := greenOperator (ContinuousLinearMap.adjoint R) (adjointTerm b) (g j) - m j
  have h2 : |⟪w, w⟫| ≤ η * ‖x j‖ * ‖w‖ := by
    refine hx.induction_on (p := fun u => |⟪w, u⟫| ≤ η * ‖x j‖ * ‖u‖) w
      (isClosed_le (by fun_prop) (by fun_prop)) fun i => ?_
    have h3 : ⟪g j, x i⟫ = ⟪x j, f i⟫ := by
      rw [← (h1 i).1, ← hgx, ContinuousLinearMap.adjoint_inner_left]
    have h4 : ⟪fibreMul volume 2 (adjointTerm b) (ContinuousLinearMap.adjoint R (g j)), x i⟫ =
        ⟪x j, fibreMul volume 2 b (R (f i))⟫ := by
      rw [← adjoint_fibreMul, ContinuousLinearMap.adjoint_inner_left, hgx, (h1 i).1]
    have h5 : ⟪m j, x i⟫ = ⟪x j, ℓ i⟫ := by rw [real_inner_comm, ← hm, real_inner_comm]
    have h6 : ⟪w, x i⟫ = ⟪x j, greenOperator R b (f i) - ℓ i⟫ := by
      refine (inner_sub_left _ _ _).trans (((congrArg₂ (· - ·) ?_ h5)).trans
        (inner_sub_right _ _ _).symm)
      exact (inner_add_left _ _ _).trans ((congrArg₂ (· + ·) h3 h4).trans
        (inner_add_right _ _ _).symm)
    rw [h6, mul_assoc, mul_comm ‖x j‖, ← mul_assoc, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 i).2 (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h2
  rcases (norm_nonneg w).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · exact le_of_mul_le_mul_right h2 h3

end FurtherProofs.InstantonKnot
