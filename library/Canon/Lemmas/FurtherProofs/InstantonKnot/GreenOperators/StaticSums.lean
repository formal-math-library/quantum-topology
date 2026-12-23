/-
Direct sums and adjoints of the Green operators of static operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators

/-!
# Sums of static Green operators

The Green operators of static operators are compatible with direct sums, adjoints and commutators.

## Main results

* `FurtherProofs.InstantonKnot.greenSum_timeGreen`: direct sums.
* `FurtherProofs.InstantonKnot.adjoint_timeGreen`: adjoints.
* `FurtherProofs.InstantonKnot.HasCommutator.comp_sub_comp`: commutators with static operators.
-/

open Function MeasureTheory WithLp
open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {G₁ : H₁ →L[ℝ] H₁}
  {G₂ : H₂ →L[ℝ] H₂}

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Direct sums of symmetric operators are symmetric. -/
theorem isSymmetric_blockTerm (h₁ : G₁.toLinearMap.IsSymmetric)
    (h₂ : G₂.toLinearMap.IsSymmetric) : (blockTerm G₁ 0 0 G₂).toLinearMap.IsSymmetric := by
  intro p q
  rw [prod_inner_apply, prod_inner_apply]
  change ⟪G₁ p.fst + 0, q.fst⟫ + ⟪0 + G₂ p.snd, q.snd⟫ =
    ⟪p.fst, G₁ q.fst + 0⟫ + ⟪p.snd, 0 + G₂ q.snd⟫
  rw [add_zero, add_zero, zero_add, zero_add]
  exact congrArg₂ (· + ·) (h₁ _ _) (h₂ _ _)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Direct sums of compact operators are compact. -/
theorem isCompactOperator_blockTerm (h₁ : IsCompactOperator G₁) (h₂ : IsCompactOperator G₂) :
    IsCompactOperator (blockTerm G₁ 0 0 G₂) := by
  have h3 : blockTerm G₁ 0 0 G₂ =
      (prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
        (.inl ℝ H₁ H₂ ∘L G₁ ∘L fstL 2 ℝ H₁ H₂ + .inr ℝ H₁ H₂ ∘L G₂ ∘L sndL 2 ℝ H₁ H₂) :=
    ContinuousLinearMap.ext fun p => ofLp_injective 2 rfl
  rw [h3]
  have h4 := (h₁.comp_clm (fstL 2 ℝ H₁ H₂)).clm_comp (ContinuousLinearMap.inl ℝ H₁ H₂)
  have h5 := (h₂.comp_clm (sndL 2 ℝ H₁ H₂)).clm_comp (ContinuousLinearMap.inr ℝ H₁ H₂)
  exact (h4.add h5).clm_comp (prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Direct sums of injective operators are injective. -/
theorem injective_blockTerm (h₁ : Injective G₁) (h₂ : Injective G₂) :
    Injective (blockTerm G₁ 0 0 G₂) := by
  intro p q hpq
  have h3 : G₁ p.fst + 0 = G₁ q.fst + 0 := congrArg (·.fst) hpq
  have h4 : 0 + G₂ p.snd = 0 + G₂ q.snd := congrArg (·.snd) hpq
  exact ofLp_injective 2 (Prod.ext (h₁ (by simpa using h3)) (h₂ (by simpa using h4)))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem compLpL_zero_apply (f : SquarePaths H₁) :
    (0 : H₁ →L[ℝ] H₂).compLpL 2 volume f = 0 := by
  simpa using add_compLpL_apply (0 : H₁ →L[ℝ] H₂) 0 f

/-- The Green operator of a sum of static operators. -/
theorem greenSum_timeGreen (h₁ : G₁.toLinearMap.IsSymmetric) (h₂ : G₂.toLinearMap.IsSymmetric) :
    greenSum (timeGreen G₁) (timeGreen G₂) = timeGreen (blockTerm G₁ 0 0 G₂) := by
  refine ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).injective ?_
  have hG := isSymmetric_blockTerm h₁ h₂
  have h3 := hasCommutator_timeGreen hG h₁ (X := fstL 2 ℝ H₁ H₂) (X' := 0)
    (ContinuousLinearMap.ext fun p => by
      change G₁ p.fst + 0 - G₁ p.fst = G₁ 0
      simp) f
  have h4 := hasCommutator_timeGreen hG h₂ (X := sndL 2 ℝ H₁ H₂) (X' := 0)
    (ContinuousLinearMap.ext fun p => by
      change 0 + G₂ p.snd - G₂ p.snd = G₂ 0
      simp) f
  rw [compLpL_zero_apply, map_zero, sub_eq_zero] at h3 h4
  rw [lpProd_greenSum]
  exact Prod.ext h3.symm h4.symm

/-- The Green operator of the static operator, run backwards, is its adjoint. -/
theorem adjoint_timeGreen (h₁ : G₁.toLinearMap.IsSymmetric) :
    adjoint (timeGreen G₁) = -timeGreen (-G₁) := by
  have h₂ : (-G₁).toLinearMap.IsSymmetric := fun x y => by
    change ⟪-G₁ x, y⟫ = ⟪x, -G₁ y⟫
    rw [inner_neg_left, inner_neg_right]
    exact congrArg Neg.neg (h₁ x y)
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f => ?_).symm
  refine induction_staticMap h₁ (P := fun f => ⟪(-timeGreen (-G₁)) g, f⟫ = ⟪g, timeGreen G₁ f⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) f
  refine induction_staticMap h₂ (P := fun g => ⟪(-timeGreen (-G₁)) g, x + G₁.compLpL 2 volume x'⟫ =
    ⟪g, timeGreen G₁ (x + G₁.compLpL 2 volume x')⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun y y' hy => ?_) g
  rw [neg_apply, timeGreen_apply h₁, hx.staticInverse_eq h₁, timeGreen_apply h₂,
    hy.staticInverse_eq h₂, neg_compLpL, neg_compLpL, neg_neg, inner_add_right, inner_add_left,
    inner_neg_left, inner_compLpL h₁]
  have h3 := (hx.compLpL G₁).inner_add (hy.compLpL G₁)
  rw [real_inner_comm, real_inner_comm _ (G₁.compLpL 2 volume x')] at h3
  rw [add_right_inj, eq_neg_iff_add_eq_zero, add_comm, h3]

/-- The commutator with a static operator. -/
theorem HasCommutator.comp_sub_comp (h₁ : G₁.toLinearMap.IsSymmetric)
    (h₂ : G₂.toLinearMap.IsSymmetric) {X X' : H₁ →L[ℝ] H₂}
    (h : HasCommutator (timeGreen G₁) (timeGreen G₂) X X') :
    X ∘L G₁ - G₂ ∘L X = G₂ ∘L X' ∘L G₁ := by
  have hS : Injective (staticInverse G₂) := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h3 := isTimeDeriv_timeGreen h₂ w
    rw [timeGreen_apply h₂, hw, map_zero, sub_zero] at h3
    refine h3.unique ((hasDerivAt_const (0 : ℝ) (0 : SquarePaths H₂)).congr_of_eventuallyEq ?_)
    exact .of_forall fun c => map_zero (cutPath 1 c)
  let T : H₁ →L[ℝ] H₂ := X ∘L G₁ - G₂ ∘L X - G₂ ∘L X' ∘L G₁
  have hT (x : SquarePaths H₁) : T.compLpL 2 volume x = 0 := by
    refine induction_staticMap (G := (0 : H₁ →L[ℝ] H₁)) (fun _ _ => by simp)
      (P := fun x => T.compLpL 2 volume x = 0) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun x x' hx => ?_) x
    have h3 := h (x + G₁.compLpL 2 volume x')
    have h4 := ((hx.compLpL G₁).compLpL X).staticInverse_eq h₂
    rw [timeGreen_apply h₁, hx.staticInverse_eq h₁, map_add] at h3
    rw [compLpL_zero_apply, add_zero]
    refine hS ?_
    simp only [T, sub_compLpL, ← compLpL_compLpL, map_sub, map_zero]
    simp only [timeGreen, ContinuousLinearMap.comp_apply, map_add] at h3 h4
    linear_combination (norm := abel) h3 + h4
  refine sub_eq_zero.1 (HasCommutator.eq (R₁ := .id ℝ _) (R₂ := .id ℝ _) (X := 0) (X' := T)
    (Y' := 0) denseRange_id injective_id (fun f => ?_) fun f => ?_)
  · exact (sub_self _).trans (hT f).symm
  · exact (sub_self _).trans (compLpL_zero_apply f).symm

end FurtherProofs.InstantonKnot
